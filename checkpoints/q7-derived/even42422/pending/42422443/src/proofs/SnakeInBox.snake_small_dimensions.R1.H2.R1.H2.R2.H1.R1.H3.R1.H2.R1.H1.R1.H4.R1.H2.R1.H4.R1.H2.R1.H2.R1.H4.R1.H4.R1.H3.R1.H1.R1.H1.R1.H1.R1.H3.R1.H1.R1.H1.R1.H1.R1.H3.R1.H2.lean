import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117010368419266646) (lf 57349) (lf 57349)) (node (lf 828759099802157192) (lf 9150548925446248644652) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430134419) (lf 120959567364166) (lf 14430134419) (lf 14430134419)) (lf 8389566565)) (node (node (lf 7379454317793297612932) (lf 136350985551916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702591025317) (lf 6493884492663606050824) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890978005) (lf 108862389141536) (lf 123709890978005) (lf 123709890978005)) (lf 17114718399)) (node (node (lf 51129505521691) (lf 6346436649659320827928) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399665325) (lf 108861046964236) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681093) (lf 122057602613296) (lf 130307497681093) (lf 130307497681093)) (lf 3424565)) (node (node (lf 1008911880453079196) (lf 7084387479601361141788) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 8781650055176219508748) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 8707863122861712195676) (lf 132507057873069) (lf 132507057873069)) (lf 3359091))) (node (node (node (lf 1335431) (lf 13423018008) (lf 1335431) (lf 1335431)) (node (lf 130304812916909) (lf 1008916279774150708) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376054855) (lf 8707583863400931000346) (lf 6376054855) (lf 6376054855)) (lf 2039929)) (node (node (lf 1294470) (lf 117660629778496) (lf 1294470) (lf 1294470)) (node (lf 4362543157) (lf 84671522357256) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 8707745996286051516448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980582593)) (node (node (lf 121506840682637) (lf 9297933715856727310360) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808193998979228) (lf 6493974566855176880140) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6912794663) (lf 120959567364166) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 125905424130211) (lf 8855211866882985787432) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 107762877497376) (lf 127008023060679) (lf 127008023060679)) (lf 69826438291503) (lf 13087522846))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 1080980472224153684) (lf 16040468655) (lf 16040468655)) (node (lf 6510256153) (lf 7305703371390492999706) (lf 6510256153) (lf 6510256153)) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 136353669906516) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 107761266884616) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 122056797306916) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 14966595743) (lf 963880281621315608) (lf 14966595743) (lf 14966595743)) (node (lf 12819325087) (lf 8781388846397831544844) (lf 12819325087) (lf 12819325087)) (node (lf 8120999977) (lf 8117450194722365145136) (lf 8120999977) (lf 8120999977)) (lf 3244369)) (node (node (lf 8412526040113556504708) (lf 8486457129393218813992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 130852890460196) (lf 745551) (lf 745551)) (lf 62129856946257) (lf 15436636262))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (node (lf 97318524526761) (lf 9150593983432754987092) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853147) (lf 8707854079378573721626) (lf 14832853147) (lf 14832853147)) (lf 16980549821)) (node (node (lf 85232590831888008332066826) (lf 136354877866086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 8707745983091911983112) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101206689) (lf 8117450188125295378468) (lf 15101206689) (lf 15101206689)) (lf 3195163)) (node (node (lf 87046201075363972919820312) (lf 8855464059666025971736) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953559225) (lf 7231970430594467725324) (lf 12953559225) (lf 12953559225)) (node (lf 16846282987) (lf 8117459212916736180292) (lf 16846282987) (lf 16846282987)) (lf 3318163)) (node (node (lf 3288670245) (lf 6862999537914772619308) (lf 3288670245) (lf 3288670245)) (node (lf 1513271053890756686) (lf 129754184122416) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16175177905) (lf 878304193461829676)))) (node (node (node (node (lf 548869) (lf 1080989267981631588) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 9150593961442522431532) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820741) (lf 120960238452816) (lf 6241820741) (lf 6241820741)) (lf 7852433461)) (node (node (lf 221195) (lf 13423247412) (lf 221195) (lf 221195)) (node (lf 134152768102564) (lf 90169080578056) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103322218709) (lf 129753110380576) (lf 139103322218709) (lf 139103322218709)) (lf 1148555359906676926)) (node (node (lf 33537319477261) (lf 8264898033328603856920) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557138605) (lf 129751768203276) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079461) (lf 108864268189756) (lf 134706081079461) (lf 134706081079461)) (lf 3424567)) (node (node (lf 11208532131) (lf 8486529180390187106332) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 96767358402586) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104396091621) (lf 3449251))) (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 9298023806540972556346) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 6936714446720102334490) (lf 122609976533143) (lf 122609976533143)) (lf 8523849851)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (node (lf 4362543129) (lf 8781370829800298774536) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 8191345248612301635616) (lf 122610245099679) (lf 122610245099679)) (lf 16712081633)) (node (node (lf 990879889489084556) (lf 8264952076524132401176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523358271) (lf 8117288045344570212364) (lf 8523358271) (lf 8523358271)) (node (lf 130857387704518) (lf 120960238452816) (lf 130857387704518) (lf 130857387704518)) (lf 3342661)) (node (node (lf 95119098552453) (lf 900825489865179176) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 122056528871456) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192090799) (lf 13087703092))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1117015866312949856) (lf 1450033) (lf 1450033)) (node (lf 1549291054145634328) (lf 7231970438291049119770) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 14020088513050675347516)) (node (node (lf 2214797321) (lf 131955757547606) (lf 2214797321) (lf 2214797321)) (node (lf 104466222637210) (lf 122054918258696) (lf 104466222637210) (lf 104466222637210)) (node (lf 6510321697) (lf 7231916400593078714404) (lf 6510321697) (lf 6510321697)) (lf 3227913)) (node (node (lf 14966579355) (lf 8265096191712208519192) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 108861046964236) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843396968488) (lf 8117459201921619902512) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3162451)) (node (node (lf 11342766243) (lf 8486466136592473571368) (lf 11342766243) (lf 11342766243)) (node (lf 12175328519692063621130) (lf 1622086) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 62129856716849) (lf 17047249022))) (node (node (node (lf 1188963496369373188) (lf 136350717116456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 132503030849705) (lf 9150593984532266614870) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569883) (lf 90170691190816) (lf 14698569883) (lf 14698569883)) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977645) (lf 8707854069482969071624) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8117504231320823922724) (lf 15504023779) (lf 15504023779)) (lf 3277089)) (node (node (lf 88521357631641) (lf 9150666008041444212760) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288670369) (lf 7674728317161321299980) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792478765) (lf 8707854102468317904964) (lf 68726792478765) (lf 68726792478765)) (lf 3228009)) (node (node (lf 97318121824421) (lf 7084387488397454164012) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271053890756686) (lf 114361826410556) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1007733) (lf 1135014320024813612)))) (node (node (node (node (lf 548871) (lf 1135039060579942512) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1008916279371497518) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364932) (lf 130856648556636) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114357)) (node (node (lf 1206988891270258698) (lf 105565599039546) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564857) (lf 107761266884616) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329564) (lf 8191147090228696973344) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17114833089)) (node (node (lf 10478164998020239958042) (lf 9150341748868272947224) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103915996946589) (lf 6493947545257412608012) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008066820260004) (lf 130854501072956) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522875)) (node (node (lf 29140078370853) (lf 9150666010240467468316) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 120956614574106) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1135039063399416036) (lf 3391869))) (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 8855473085556978401338) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122060220711062) (lf 8707601877799440515098) (lf 122060220711062) (lf 122060220711062)) (lf 16980599019)) (node (node (lf 1237015) (lf 15034024032) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 7231862342004387381256) (lf 12416622761) (lf 12416622761)) (node (lf 1008928926708973726) (lf 8781650066171335786528) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 1144052860462170336)) (node (node (lf 1302559) (lf 7822257240352062128152) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 90169349013516) (lf 4228243487) (lf 4228243487)) (node (lf 7584145509) (lf 129757136912476) (lf 7584145509) (lf 7584145509)) (lf 3260743)) (node (node (lf 99517413499013) (lf 1008916278968844328) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 96768029491236) (lf 114912455598217) (lf 114912455598217)) (lf 140203773485231) (lf 1638595))) (node (node (node (lf 4764917767) (lf 94569274638376) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446957) (lf 1117018065336205412) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869851) (lf 7674728324857902694426) (lf 6241869851) (lf 6241869851)) (lf 16980599021)) (node (node (lf 87971199107208) (lf 131956428636256) (lf 87971199107208) (lf 87971199107208)) (node (lf 137451705688218) (lf 7305703361494888349704) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101321437) (lf 8191147092427720228900) (lf 15101321437) (lf 15101321437)) (lf 3178765)) (node (node (lf 1318945) (lf 9298113859841822457880) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568176) (lf 129751768203276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449976939) (lf 8191345257408394657840) (lf 7449976939) (lf 7449976939)) (lf 3178845)) (node (node (lf 11745419427) (lf 9150593959243499175976) (lf 11745419427) (lf 11745419427)) (node (lf 15705260226) (lf 1933420) (lf 15705260226) (lf 15705260226)) (lf 7583965233) (lf 1116999920173121560))) (node (node (node (lf 1188972293469052932) (lf 105564659515436) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 864788446912544936) (lf 9150621006130030886998) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725718605909) (lf 7674584212968361459744) (lf 68725718605909) (lf 68725718605909)) (lf 9335178535360133824700)) (node (node (lf 837756402579759250) (lf 7084252369413516525592) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311917) (lf 8781713103371979554824) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 8781641061171104284708) (lf 15504007331) (lf 15504007331)) (lf 3309861)) (node (node (lf 123705863954585) (lf 9150341751067296202780) (lf 123705863954585) (lf 123705863954585)) (node (lf 7121298999747529801888) (lf 8117459182130410602508) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68726792429613) (lf 8191291226307494019142) (lf 68726792429613) (lf 68726792429613)) (lf 3244397)) (node (node (lf 97318121808009) (lf 954873083708735532) (lf 97318121808009) (lf 97318121808009)) (node (lf 15034097864) (lf 130854501072956) (lf 15034097864) (lf 15034097864)) (lf 2007251) (lf 1035935129564659776)))) (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 9297996781644673400884) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 87971265249306) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547861)) (node (node (lf 10470137988) (lf 136351925076026) (lf 10470137988) (lf 10470137988)) (node (lf 1564823) (lf 122054918258696) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 8117414157129253093408) (lf 1826911) (lf 1826911)) (lf 17114734785)) (node (node (lf 103914386186381) (lf 8264916047727113371672) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084401006900703232156) (lf 8707556834106585333772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008066820014244) (lf 122058944790596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408193)) (node (node (lf 88255274414894044227608610) (lf 8412724190796216795166) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 90170691190816) (lf 1630279) (lf 1630279)) (lf 1135039063399366828) (lf 3383707))) (node (node (node (lf 4630814725) (lf 102265050841116) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567662002214) (lf 9298167925027583557696) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967255) (lf 114359544709146) (lf 8120967255) (lf 8120967255)) (lf 17114816731)) (node (node (lf 14429659287) (lf 117661971955796) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 8707601867903835865096) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 107763145932836) (lf 1843297) (lf 1843297)) (lf 1144050660901912768)) (node (node (lf 105014166282395) (lf 8412580072309605793816) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 7674584201973245181964) (lf 12953575599) (lf 12953575599)) (node (lf 7584145449) (lf 7231970450385677025328) (lf 7584145449) (lf 7584145449)) (lf 3195211)) (node (node (lf 6641602578041397330052) (lf 1117002670025932840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514207752328) (lf 114360215797796) (lf 110514207752328) (lf 110514207752328)) (lf 1144046262788374702) (lf 15033171979))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (node (lf 11216124826914795126824) (lf 8265105231896812109908) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 104576584825608357357961242) (lf 8117459189826991996954) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067180221)) (node (node (lf 101165808427144) (lf 126459138850916) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026781) (lf 7231970428395444469768) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321377) (lf 7305757420083579682852) (lf 15101321377) (lf 15101321377)) (lf 3293453)) (node (node (lf 53330676293661) (lf 8855401009271242670104) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575601) (lf 8117360102938608271372) (lf 12953575601) (lf 12953575601)) (node (lf 16040960235) (lf 8781650074967428808752) (lf 16040960235) (lf 16040960235)) (lf 3293533)) (node (node (lf 15503515783) (lf 8855473075661373751336) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 108863462883376) (lf 6375989319) (lf 6375989319)) (lf 16175194321) (lf 1026927928699289640))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564863656) (lf 9150666050922397696102) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839366271999406669852) (lf 8781388857392947822624) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1720444884026638398)) (node (node (lf 981886983952621714) (lf 8855139800492854706200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810909) (lf 1146892) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 107763951239216) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 123708011454621) (lf 900814493943431196) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 8191345237617185357836) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 8781641079862801956934) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162479)) (node (node (lf 828759099802173604) (lf 8265096202707324796972) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430150867) (lf 122058944790596) (lf 14430150867) (lf 14430150867)) (lf 137455329886418) (lf 963886881576763476))))) (node (node (node (node (node (lf 90117) (lf 1026943873429831776) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 122059079008326) (lf 14698569875) (lf 14698569875)) (lf 8389566549)) (node (node (lf 900812294652502150) (lf 138550008840236) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103366442524836) (lf 8190984947447971807240) (lf 103366442524836) (lf 103366442524836)) (node (lf 139103322218715) (lf 114359947362336) (lf 139103322218715) (lf 139103322218715)) (lf 17114587327)) (node (node (lf 33537051025421) (lf 900812294651707416) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 114358605185036) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497681061) (lf 129754184122416) (lf 130307497681061) (lf 130307497681061)) (lf 3506485)) (node (node (lf 1008911880453079192) (lf 9297996768450533867548) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221260487139394) (lf 8781713105571002810380) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104127639781) (lf 8781650099156684619868) (lf 139104127639781) (lf 139104127639781)) (lf 3506547))) (node (node (node (lf 1597575) (lf 116558433779736) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 9298167918430513791028) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839052823) (lf 8781370839695903424538) (lf 5839052823) (lf 5839052823)) (lf 16712114361)) (node (node (lf 1425542) (lf 125357211287616) (lf 1425542) (lf 1425542)) (node (lf 3825639465) (lf 6493947543058389352456) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 8781532972581023940640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980517089)) (node (node (lf 121508719763613) (lf 7822203197156533583896) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592315) (lf 6936696424625011425292) (lf 4362592315) (lf 4362592315)) (node (lf 13208364209366475784230) (lf 122059079008326) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3227973)) (node (node (lf 99517413499043) (lf 8855247895680004816936) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575462789314) (lf 108862389141536) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 110621361578709332567834702) (lf 13087604776))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1117009269243183188) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 8117360110635189665818) (lf 8120868889) (lf 8120868889)) (lf 2072701)) (node (node (lf 14429642887) (lf 138552693194836) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405299277976) (lf 108860778528776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338081) (lf 129753378816036) (lf 6510338081) (lf 6510338081)) (lf 3383707)) (node (node (lf 122608365609119) (lf 1117002668952191000) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 96766418878476) (lf 17114325179) (lf 17114325179)) (node (lf 8121098281) (lf 8191237171017337569328) (lf 8121098281) (lf 8121098281)) (lf 3260753)) (node (node (lf 8412526040113757855876) (lf 8855392010868080934952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 1441840) (lf 876623) (lf 876623)) (lf 62129856946225) (lf 16107724912))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 8855464092651374805076) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070931) (lf 8781641055673546145818) (lf 14967070931) (lf 14967070931)) (lf 16980484317)) (node (node (lf 85232590957989897477251082) (lf 136355548954736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064438813) (lf 8781532959386884407304) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714698912) (lf 8191237164420267802660) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490077)) (node (node (lf 10625756967207516225564) (lf 9150611964845915668504) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557105825) (lf 7305757406889440149516) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126030764565946594) (lf 8191246189211708604484) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3514795)) (node (node (lf 2751766537) (lf 7084360466799689891884) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580942) (lf 130853695766576) (lf 184724396580942) (lf 184724396580942)) (lf 132507057660081) (lf 1026927928967725100)))) (node (node (node (node (lf 90119) (lf 1135032463510175844) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 8486529189186280128556) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852499029) (lf 129756331606096) (lf 7852499029) (lf 7852499029)) (lf 16980582645)) (node (node (lf 1155085) (lf 123157382692916) (lf 1155085) (lf 1155085)) (node (lf 134153036538020) (lf 1114120) (lf 134153036538020) (lf 134153036538020)) (node (lf 123709890928797) (lf 130852622024736) (lf 123709890928797) (lf 123709890928797)) (lf 17114833145)) (node (node (lf 51129505521677) (lf 8412471985918548705304) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557138589) (lf 130851279847436) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497435301) (lf 120958896275516) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)) (node (node (lf 15235063971) (lf 8855464061865049227292) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 103364428267546) (lf 125908377215173) (lf 125908377215173)) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130304812884109) (lf 8412670162993851039802) (lf 130304812884109) (lf 130304812884109)) (node (lf 122060220809414) (lf 7674584209669826576410) (lf 122060220809414) (lf 122060220809414)) (lf 8389615707)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (node (lf 3825541145) (lf 90169080578056) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 8707854082677108604960) (lf 140202699612319) (lf 140202699612319)) (lf 16712081601)) (node (node (lf 990895282853224602) (lf 8412526029114077249560) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341807) (lf 8191075021639542636556) (lf 4228341807) (lf 4228341807)) (node (lf 130857387704486) (lf 122059750096976) (lf 130857387704486) (lf 130857387704486)) (lf 3162439)) (node (node (lf 125905692598437) (lf 8412580081105698816040) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 129753110380576) (lf 114912455614661) (lf 114912455614661)) (lf 132507192058031) (lf 13087752250))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446959) (lf 1144037464077221984) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549304248956272664) (lf 8117414153830718210074) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 14020088513050675216444)) (node (node (lf 10330428900450345598984) (lf 136353804124246) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 137451705696443) (lf 129751499767816) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332555735073) (lf 7305703376888051138596) (lf 53332555735073) (lf 53332555735073)) (lf 3260681)) (node (node (lf 14966579351) (lf 8412670144302153367576) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 114358605185036) (lf 1581121) (lf 1581121)) (node (lf 1621361844068073512) (lf 8191246178216592326704) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3227993)) (node (node (lf 11745435815) (lf 8855401018067335692328) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 1704016) (lf 1794243) (lf 1794243)) (lf 7584194641) (lf 954870333587488792))) (node (node (node (lf 1188972292462395396) (lf 138549740404776) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607919) (lf 8855464093750886432854) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846119067) (lf 6493992592248802672672) (lf 16846119067) (lf 16846119067)) (lf 139104664527037)) (node (node (lf 102815008776339) (lf 6198808653873847435288) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977629) (lf 8781641045777941495816) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 8191291207615796346916) (lf 15772459235) (lf 15772459235)) (lf 3326241)) (node (node (lf 106113677910173) (lf 8412471988117571960860) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953526449) (lf 8117450174931155845132) (lf 12953526449) (lf 12953526449)) (node (lf 68727060930661) (lf 8781641078763290329156) (lf 68727060930661) (lf 68727060930661)) (lf 3309929)) (node (node (lf 92919941079177) (lf 900822191598682156) (lf 92919941079177) (lf 92919941079177)) (node (lf 184725470445649) (lf 120958896275516) (lf 184725470445649) (lf 184725470445649)) (lf 1666398940121808978) (lf 1026927929504596020)))) (node (node (node (node (lf 286739) (lf 1144046259834699888) (lf 286739) (lf 286739)) (node (lf 59927477723173) (lf 1026930677881012270) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960574963908) (lf 129757271130206) (lf 120960574963908) (lf 120960574963908)) (lf 16980549861)) (node (node (lf 9887652997285959254020) (lf 13423296570) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515687) (lf 108860778528776) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520860) (lf 8707655924293503942688) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17114800369)) (node (node (lf 88521223397517) (lf 900814493674995736) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905971885) (lf 6936669403027247153164) (lf 139100905971885) (lf 139100905971885)) (node (lf 1062975421309026468) (lf 108864805060676) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277117)) (node (node (lf 55528357437477) (lf 7822176178857304195102) (lf 55528357437477) (lf 55528357437477)) (node (lf 954873085387358340) (lf 122056126218266) (lf 954873085387358340) (lf 954873085387358340)) (lf 1080994218402152620) (lf 3416479))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877965025420) (lf 954873085050912832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510272597) (lf 96767358402586) (lf 6510272597) (lf 6510272597)) (lf 16980599003)) (node (node (lf 10268893331) (lf 15302459492) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 7305649318299359805448) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479582) (lf 8781713116566119088160) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1144052860462170304)) (node (node (lf 52229017165851) (lf 8264979098121896673304) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341871) (lf 6493992581253686394892) (lf 8523341871) (lf 8523341871)) (node (lf 8121016421) (lf 130856648556636) (lf 8121016421) (lf 8121016421)) (lf 3293511)) (node (node (lf 125906229502117) (lf 1026930677478359080) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792580) (lf 103365099356196) (lf 114362699792580) (lf 114362699792580)) (lf 140203773452463) (lf 14227767307))) (node (node (node (lf 4765048839) (lf 95668786282536) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 1080990367828803686) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376087635) (lf 8117450182627737239578) (lf 6376087635) (lf 6376087635)) (lf 16980599005)) (node (node (lf 101165808427158) (lf 136354475212896) (lf 101165808427158) (lf 101165808427158)) (node (lf 1548349) (lf 8117360100739585015816) (lf 1548349) (lf 1548349)) (node (lf 123710025212065) (lf 8707655926492527198244) (lf 123710025212065) (lf 123710025212065)) (lf 3195149)) (node (node (lf 35736342749209) (lf 9371900836136794882072) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238779568160) (lf 130851279847436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742819) (lf 8707854091473201627184) (lf 7315742819) (lf 7315742819)) (lf 3195229)) (node (node (lf 15503515811) (lf 8486529186987256873000) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1949806) (lf 5436465223) (lf 5436465223)) (lf 16175194349) (lf 878296496611885096))) (node (node (node (lf 92919001325703) (lf 13423181868) (lf 92919001325703) (lf 92919001325703)) (node (lf 1080961229026328744) (lf 8855473108646722584676) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057693) (lf 8117306070738196004896) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 981871590655615122) (lf 7822122132363240767512) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311901) (lf 84671790792716) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 8707863092075386617892) (lf 15772442787) (lf 15772442787)) (lf 3440943)) (node (node (lf 123708011454623) (lf 6641602571436743295004) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 8191246158425383026700) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 8781587036667273412678) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260781)) (node (node (lf 101716168319113) (lf 1008916279237279788) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107839688) (lf 108864805060676) (lf 16107839688) (lf 16107839688)) (lf 2056419) (lf 1080971125838446656)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 8265006135112823734324) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283844) (lf 6936696432321592819738) (lf 134155184283844) (lf 134155184283844)) (lf 16443547829)) (node (node (lf 11543879812) (lf 138550948364346) (lf 11543879812) (lf 11543879812)) (node (lf 1368215) (lf 129751499767816) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 8781496943784004911136) (lf 69825498701915) (lf 69825498701915)) (lf 17114603713)) (node (node (lf 121506572230797) (lf 8412490000317058220056) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697964) (lf 8781343810401557757964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 8855473070163815612446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511682) (lf 1310752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1957999) (lf 3473791))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 1360147564766552102) (lf 8855473088855513284672) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6510272537) (lf 120956614574106) (lf 6510272537) (lf 6510272537)) (lf 17114816699)) (node (node (lf 10671546515) (lf 123159530176596) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 8781388844198808289288) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 108862657576996) (lf 6510338141) (lf 6510338141)) (lf 1135043461647171776)) (node (node (lf 122606352326811) (lf 8486367048604578218008) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 8117306059743079727116) (lf 12953575583) (lf 12953575583)) (node (lf 8121016361) (lf 8707709976285125509168) (lf 8121016361) (lf 8121016361)) (lf 3244363)) (node (node (lf 8412526040113757855906) (lf 7896161319033439420456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699792520) (lf 120957285662756) (lf 114362699792520) (lf 114362699792520)) (lf 1144046262788341934) (lf 15033172035))) (node (node (node (lf 13355786375) (lf 13423149096) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333678124) (lf 8412679184486756958292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967087323) (lf 8191246166121964421146) (lf 14967087323) (lf 14967087323)) (lf 139105067049149)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 8117414143935113560072) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305041) (lf 8117414159328276348964) (lf 15101305041) (lf 15101305041)) (lf 3326221)) (node (node (lf 53330676293657) (lf 9150548914451132366872) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575585) (lf 8191147079233580695564) (lf 12953575585) (lf 12953575585)) (node (lf 15906726115) (lf 8781713125362212110384) (lf 15906726115) (lf 15906726115)) (lf 3162463)) (node (node (lf 8486285992611741450374) (lf 9150620980841263448104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 114361021104176) (lf 7449731143) (lf 7449731143)) (lf 16175194289) (lf 1035935127954047016))) (node (node (node (lf 756688309476966532) (lf 125355869110316) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11363716799950966136868) (lf 76974940848136) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12839492374438441861148) (lf 96767761055776) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816751)) (node (node (lf 1286173) (lf 9150287705672744402968) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 96766418878476) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 108863462883376) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 123708011454617) (lf 6862999529118679597084) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 8707854071681992327180) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 8707863110767084290118) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3285391)) (node (node (lf 792726454291169416) (lf 8412670155297269645356) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698586323) (lf 129755526299716) (lf 14698586323) (lf 14698586323)) (lf 2007157) (lf 1008922877850550356))))) (node (node (node (node (node (lf 155653) (lf 1117015865977405536) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 8486511174787770613804) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043744303020015894674) (lf 129755660517446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566517)) (node (node (lf 900812294652502148) (lf 102266661453876) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098981675520925860) (lf 8707493781512778776584) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123709890977949) (lf 120957017227296) (lf 123709890977949) (lf 123709890977949)) (lf 140204578824415)) (node (node (lf 51129237069837) (lf 7822176175558769311768) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 120955675049996) (lf 139100906021037) (lf 139100906021037)) (node (lf 125909316706469) (lf 130853695766576) (lf 125909316706469) (lf 125909316706469)) (lf 3522869)) (node (node (lf 1008911880453062808) (lf 9298023790048298139676) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1459212463387459588) (lf 87971265249306) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 130307900350637) (lf 8781713149551467921500) (lf 130307900350637) (lf 130307900350637)) (lf 3539315))) (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8855473082258443518004) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 90170288537626) (lf 52232641372183) (lf 52232641372183)) (lf 16712106168)) (node (node (lf 1425566) (lf 126456722931776) (lf 1425566) (lf 1425566)) (node (lf 8120639541) (lf 7231817306008113594376) (lf 8120639541) (lf 8120639541)) (node (lf 123710025195679) (lf 8191246169420499304480) (lf 123710025195679) (lf 123710025195679)) (lf 16980517057)) (node (node (lf 121508719730829) (lf 900818891721572376) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 7231844329804901122060) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 129755660517446) (lf 131407143526599) (lf 131407143526599)) (lf 3260741)) (node (node (lf 125905692565667) (lf 7822257249148155150376) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 114359947362336) (lf 963880284776317062) (lf 963880284776317062)) (lf 110620845065368920025317422) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 1144030867007455316) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 8191147086930162090010) (lf 8120967193) (lf 8120967193)) (lf 68727329366109)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 114358336749576) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 53332689952801) (lf 130852890460196) (lf 53332689952801) (lf 53332689952801)) (lf 3178761)) (node (node (lf 10671579287) (lf 1135017067461705752) (lf 10671579287) (lf 10671579287)) (node (lf 12819226783) (lf 103363488743436) (lf 12819226783) (lf 12819226783)) (node (lf 1621361844068073572) (lf 8707746005082144538672) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3293521)) (node (node (lf 3154452519) (lf 9150539916047970631720) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 1540156) (lf 647179) (lf 647179)) (lf 7584211025) (lf 16644595832))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 9150611997831264501844) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 8707863086577828479002) (lf 16846151899) (lf 16846151899)) (lf 16980484285)) (node (node (lf 87421711769747) (lf 138554572243056) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860077) (lf 8191246156226359771144) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 8117459195324550135844) (lf 6913040483) (lf 6913040483)) (lf 3211553)) (node (node (lf 10625756967207516225560) (lf 8855473066865280729112) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953559217) (lf 8117414146134136815628) (lf 12953559217) (lf 12953559217)) (node (lf 1941613) (lf 8191291225207982391364) (lf 1941613) (lf 1941613)) (lf 3408231)) (node (node (lf 3825606697) (lf 900818893063749676) (lf 3825606697) (lf 3825606697)) (node (lf 184725470322766) (lf 107764756545596) (lf 184725470322766) (lf 184725470322766)) (lf 16174948529) (lf 1080971124496269356)))) (node (node (node (node (lf 155655) (lf 1144039662764933220) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 9150611975841031946284) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510330785989) (lf 122060555403356) (lf 121510330785989) (lf 121510330785989)) (lf 16712114405)) (node (node (lf 1206980094170578948) (lf 131953475846196) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 516153) (lf 96766150443016) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 7305703374689027883040) (lf 139103053717661) (lf 139103053717661)) (lf 17114833137)) (node (node (lf 51131384602653) (lf 8486258962213521129496) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472885) (lf 5903651734897633214476) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705543946405) (lf 122058407919676) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)) (node (node (lf 124255955353763) (lf 9150611967044938924060) (lf 124255955353763) (lf 124255955353763)) (node (lf 117111478853765) (lf 107762474844186) (lf 117111478853765) (lf 117111478853765)) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (node (lf 846773498580074636) (lf 9150539925943575281722) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122060220809366) (lf 8117306067439661121562) (lf 122060220809366) (lf 122060220809366)) (lf 8389615675)) (node (node (lf 14161240211) (lf 14228717652) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 6493992579054663139336) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 8781641058972081029152) (lf 140202699579551) (lf 140202699579551)) (lf 16711950529)) (node (node (lf 990895282651873420) (lf 8486313005409049673752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341791) (lf 8707583855704349605900) (lf 4228341791) (lf 4228341791)) (node (lf 127008761233574) (lf 130855843250256) (lf 127008761233574) (lf 127008761233574)) (lf 3211591)) (node (node (lf 125906229469349) (lf 8855301938875533361192) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 130852622024736) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735727) (lf 13087801408))) (node (node (node (lf 2617319431) (lf 13423067166) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 1035953272043389028) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 8781496940485470027802) (lf 1794139) (lf 1794139)) (lf 14020088513050138345532)) (node (node (lf 88520954929289) (lf 125359358771296) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004373065261210) (lf 130851011411976) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510223393) (lf 7674638258362913259556) (lf 6510223393) (lf 6510223393)) (lf 3293449)) (node (node (lf 14966841503) (lf 8486457120597125791768) (lf 14966841503) (lf 14966841503)) (node (lf 35738221944865) (lf 120955675049996) (lf 35738221944865) (lf 35738221944865)) (node (lf 1621361844068057128) (lf 8707755012281399296048) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3277145)) (node (node (lf 11342766215) (lf 9150548923247225389096) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 1802332) (lf 1925315) (lf 1925315)) (lf 7584194609) (lf 963877532842246168))) (node (node (node (lf 9740061028098481635332) (lf 98967589650476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751766697) (lf 9150611998930776129622) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224371956933029675162) (lf 6936714450018637217824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664395965)) (node (node (lf 120407194820755) (lf 6346382606463792283672) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311925) (lf 8707863076682223829000) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 8191345250811324891172) (lf 15369789603) (lf 15369789603)) (lf 3195173)) (node (node (lf 123705863954589) (lf 8486258964412544385052) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526433) (lf 8191237151226128269324) (lf 12953526433) (lf 12953526433)) (node (lf 62129722662957) (lf 8781650085962545086532) (lf 62129722662957) (lf 62129722662957)) (lf 3178861)) (node (node (lf 97318121824393) (lf 9297996777246626889772) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353737) (lf 122058407919676) (lf 132506252353737) (lf 132506252353737)) (lf 2056437) (lf 1080971125033140276)))) (node (node (node (node (lf 548883) (lf 85772107743256) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 7084387492795500675124) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283858) (lf 130856782774366) (lf 134155184283858) (lf 134155184283858)) (lf 16980549845)) (node (node (lf 95118293049477) (lf 123157785346106) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515671) (lf 114358336749576) (lf 1515671) (lf 1515671)) (node (lf 1135028616763703452) (lf 8781442900588476366880) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17114800353)) (node (node (lf 103914654638235) (lf 7822194189957278826520) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971869) (lf 8117261023746805940236) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099004218327990436) (lf 114362363281476) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3350935)) (node (node (lf 55528894308389) (lf 8264898036627138740254) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 129752707727386) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1135039063399415980) (lf 3539325))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 1008916280579457088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120885333) (lf 103364428267546) (lf 8120885333) (lf 8120885333)) (lf 16980598971)) (node (node (lf 10671562903) (lf 16107765872) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 8117306057544056471560) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621446814) (lf 96768029491236) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1144052860462039232)) (node (node (lf 88521357615255) (lf 8855274908481676066840) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 7231862344203410636812) (lf 8523341855) (lf 8523341855)) (node (lf 6913040425) (lf 129757271130206) (lf 6913040425) (lf 6913040425)) (lf 3342663)) (node (node (lf 125905692565637) (lf 1035937876733116456) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 107763145932836) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144046262788374758) (lf 14228676692))) (node (node (node (lf 1122439) (lf 98967321215016) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681343016) (lf 1117019164847833190) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255168603) (lf 8191237158922709663770) (lf 8255168603) (lf 8255168603)) (lf 16980598973)) (node (node (lf 101165338640520) (lf 138553498501216) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026805) (lf 8191147077034557440008) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321425) (lf 8781442902787499622436) (lf 15101321425) (lf 15101321425)) (lf 3244301)) (node (node (lf 35736342732825) (lf 8265105198911463276568) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779502624) (lf 7231916387398939181068) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8255283307) (lf 8781641067768174051376) (lf 8255283307) (lf 8255283307)) (lf 3244381)) (node (node (lf 11745419399) (lf 8855464068462118993960) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 103365904662576) (lf 6376005711) (lf 6376005711)) (lf 132507192107217) (lf 878300894658461736))) (node (node (node (lf 92919001325701) (lf 116559775957036) (lf 92919001325701) (lf 92919001325701)) (node (lf 1080969475564880044) (lf 9150621013826612281444) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725718556701) (lf 8191093047033168429088) (lf 68725718556701) (lf 68725718556701)) (lf 1720444884832075838)) (node (node (lf 981886983952629915) (lf 7895909108658213191704) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661785629) (lf 87970325725196) (lf 33538661785629) (lf 33538661785629)) (node (lf 8634112179769926238370) (lf 8781650068370359042084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457327)) (node (node (lf 106113677893785) (lf 6862963500321660567580) (lf 106113677893785) (lf 106113677893785)) (node (lf 581699) (lf 8707754992490189996044) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 8191345269503022563398) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309933)) (node (node (lf 101716705222793) (lf 1135017068803883052) (lf 101716705222793) (lf 101716705222793)) (node (lf 16107962577) (lf 114362363281476) (lf 16107962577) (lf 16107962577)) (lf 2056403) (lf 116561655914580)))) (node (node (node (node (lf 1597573) (lf 102264782405656) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 9298023803242437673012) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 7231844337501482516506) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 11544002701) (lf 13423345728) (lf 11544002701) (lf 11544002701)) (node (lf 104465954029718) (lf 130851011411976) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701855) (lf 8117450185926272122912) (lf 69825498701855) (lf 69825498701855)) (lf 16980582641)) (node (node (lf 121508719730843) (lf 8855211858086892765208) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 6051252709085342334988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449927779) (lf 130855037943876) (lf 7449927779) (lf 7449927779)) (lf 3547567)) (node (node (lf 88255274414894044227608580) (lf 8264916056523206393896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027664488512300269574) (lf 96767761055776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 69826572574827) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 13423050780) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 963886881912307796) (lf 11879702695) (lf 11879702695)) (node (lf 8120885273) (lf 122056126218266) (lf 8120885273) (lf 8120885273)) (lf 16846250171)) (node (node (lf 14429642899) (lf 125358553464916) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 96766150443016) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 114360215797796) (lf 53332690051153) (lf 53332690051153)) (lf 3252619)) (node (node (lf 10805829783) (lf 8855301930079440338968) (lf 10805829783) (lf 10805829783)) (node (lf 17114341567) (lf 8191093036038052151308) (lf 17114341567) (lf 17114341567)) (node (lf 8121098341) (lf 7305793455477668479024) (lf 8121098341) (lf 8121098341)) (lf 3178833)) (node (node (lf 8412490009117514285188) (lf 8265096200508301541416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362699776136) (lf 122056797306916) (lf 114362699776136) (lf 114362699776136)) (lf 1974385) (lf 15033983072))) (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (node (lf 11216124835161333678120) (lf 8486466160781729382484) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853203) (lf 8707755000186771390490) (lf 14832853203) (lf 14832853203)) (lf 16980549869)) (node (node (lf 32437673631771) (lf 136354743648356) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504365) (lf 8117450172732132589576) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890896033) (lf 8707709969688055742500) (lf 123709890896033) (lf 123709890896033)) (lf 3424537)) (node (node (lf 10625612834976808796184) (lf 9150593950447406153752) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557171377) (lf 8707655913298387664908) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 8117450201319434911804) (lf 16846266603) (lf 16846266603)) (lf 3211615)) (node (node (lf 1384489) (lf 9150666016837537234984) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 120958090969136) (lf 7449862223) (lf 7449862223)) (lf 132507191877809) (lf 1080971124227833896))) (node (node (node (lf 900803497552822404) (lf 126455380754476) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1387172460931514421) (lf 5903588682303826657288) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12839492372788973043740) (lf 103364830920736) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816735)) (node (node (lf 18143888236557) (lf 9297861658262689251352) (lf 18143888236557) (lf 18143888236557)) (node (lf 95509714830349899919622172) (lf 103363488743436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6778560549) (lf 114361021104176) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 864779649745649816) (lf 7084360458003596869660) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1728707) (lf 8781641047976964751372) (lf 1728707) (lf 1728707)) (node (lf 132507057873125) (lf 8781650087062056714310) (lf 132507057873125) (lf 132507057873125)) (lf 3309935)) (node (node (lf 828755251310133384) (lf 9150539918246993887276) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916691) (lf 130855037943876) (lf 14295916691) (lf 14295916691)) (lf 8389599349) (lf 1117009268907638868))))) (node (node (node (node (node (lf 286725) (lf 1035953271707844708) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 130855172161606) (lf 1744981) (lf 1744981)) (lf 7852564533)) (node (node (lf 106507) (lf 105565196386356) (lf 106507) (lf 106507)) (node (lf 134153036562613) (lf 84671522357256) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510733455517) (lf 122056528871456) (lf 121510733455517) (lf 121510733455517)) (lf 140203773386943)) (node (node (lf 51131384569883) (lf 7895963151853741735960) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 122055186694156) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081079493) (lf 107764756545596) (lf 134706081079493) (lf 134706081079493)) (lf 3359031)) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 1459221259480481796) (lf 1261594) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639725) (lf 8781713150650979549278) (lf 139104127639725) (lf 139104127639725)) (lf 3252619))) (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 8265006138411358617658) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631495) (lf 6493992588950267789338) (lf 122609976631495) (lf 122609976631495)) (lf 2056315)) (node (node (lf 11678236806) (lf 131954281152576) (lf 11678236806) (lf 11678236806)) (node (lf 4362543145) (lf 8707556831907562078216) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8707755003485306273824) (lf 123710025162911) (lf 123710025162911)) (lf 16980385985)) (node (node (lf 846764701413228684) (lf 7822230218754297856024) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592287) (lf 7305631306099873546252) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 130855172161606) (lf 131407143297191) (lf 131407143297191)) (lf 3293509)) (node (node (lf 99517413531813) (lf 8855274917277769089064) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 120957017227296) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203907735787) (lf 13087653934))) (node (node (node (lf 882795696314450053) (lf 131951865233436) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1071961176731410598) (lf 1080987069293920352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956272724) (lf 8781442897289941483546) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 68726792364093)) (node (node (lf 31338296188937) (lf 126458199326806) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001528610971) (lf 120955406614536) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321745) (lf 6936768495413189017636) (lf 6510321745) (lf 6510321745)) (lf 3211529)) (node (node (lf 12819095707) (lf 7896161310237346398232) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 107761535320076) (lf 17114325167) (lf 17114325167)) (node (lf 1621357445350457384) (lf 8781532981377116962864) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3342673)) (node (node (lf 6912548903) (lf 8265105207707556298792) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1605700) (lf 876635) (lf 876635)) (lf 7584210993) (lf 16913031292))) (node (node (node (lf 1122313) (lf 131952670539816) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 8486511197877514797142) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 8781713113267584204826) (lf 14967070875) (lf 14967070875)) (lf 16980353213)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860061) (lf 8781541966586139164680) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181492323) (lf 8191246171619522560036) (lf 7181492323) (lf 7181492323)) (lf 3244321)) (node (node (lf 10625756967207516209176) (lf 9150620972045170425880) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953559201) (lf 7305793435686459179020) (lf 12953559201) (lf 12953559201)) (node (lf 68726792478821) (lf 8191345268403510935620) (lf 68726792478821) (lf 68726792478821)) (lf 3211625)) (node (node (lf 3288670217) (lf 9297969755648862617644) (lf 3288670217) (lf 3288670217)) (node (lf 1513271053890756686) (lf 108864268189756) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1085498367919390896) (lf 1116999921515298860)))) (node (node (node (node (lf 286727) (lf 1144040762276560998) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 8855473077860397006892) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206597) (lf 129757136912476) (lf 134705007206597) (lf 134705007206597)) (lf 16712114389)) (node (node (lf 1206988890263601156) (lf 138550545711156) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1396149973103722518) (lf 103363220307976) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1135030266232520916) (lf 8117360113933724549152) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114833121)) (node (node (lf 51131384569869) (lf 8855193843688383250456) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557073053) (lf 84671790792716) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820260036) (lf 129754989428796) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391803)) (node (node (lf 1351717) (lf 9150620974244193681436) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 108861986488346) (lf 125907571875973) (lf 125907571875973)) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 872488965) (lf 136349643374616) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025444) (lf 9298167921729048674362) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 118211594469526) (lf 8191093043734633545754) (lf 118211594469526) (lf 118211594469526)) (lf 17114833147)) (node (node (lf 115459056910483) (lf 14362935382) (lf 115459056910483) (lf 115459056910483)) (node (lf 12953526453) (lf 6936714436824497684488) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479638) (lf 8707863089876363362336) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 16175079617)) (node (node (lf 990895282853224588) (lf 8855247886883911794712) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341883) (lf 8781370831999322030092) (lf 8523341883) (lf 8523341883)) (node (lf 130857387475110) (lf 122060555403356) (lf 130857387475110) (lf 130857387475110)) (lf 3227975)) (node (node (lf 125905424130181) (lf 954873083440300072) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614601) (lf 1343524) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994799) (lf 1638411))) (node (node (node (lf 4764803079) (lf 136350046027806) (lf 4764803079) (lf 4764803079)) (node (lf 62125695672361) (lf 1080989268317175908) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376104027) (lf 7305793443383040573466) (lf 6376104027) (lf 6376104027)) (lf 14020088509751603462204)) (node (node (lf 101715631349897) (lf 126458870415456) (lf 101715631349897) (lf 101715631349897)) (node (lf 137451571470490) (lf 7231916385199915925512) (lf 137451571470490) (lf 137451571470490)) (node (lf 123710025212113) (lf 8117360116132747804708) (lf 123710025212113) (lf 123710025212113)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 9150539907251877609496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96716463925156082222497824) (lf 122055186694156) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 8781541988576371720240) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 15503532199) (lf 8855446054063609479208) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 1818718) (lf 1925339) (lf 1925339)) (lf 62129722499121) (lf 1008913529116033048))) (node (node (node (lf 1188972293469052934) (lf 102266124582956) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 132503030833321) (lf 8855473100950141190230) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810525) (lf 7231862355198526914592) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 6862891440528599253016) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221912093) (lf 8781650052977196253192) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 8707854084876131860516) (lf 15772475619) (lf 15772475619)) (lf 3227941)) (node (node (lf 106113677910169) (lf 8855193845887406506012) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953460897) (lf 8781532961585907662860) (lf 12953460897) (lf 12953460897)) (node (lf 68727060930605) (lf 8781713136357328388164) (lf 68727060930605) (lf 68727060930605)) (lf 3195245)) (node (node (lf 101716705222821) (lf 9298023798844391161900) (lf 101716705222821) (lf 101716705222821)) (node (lf 131956429430984) (lf 129754989428796) (lf 131956429430984) (lf 131956429430984)) (lf 2007267) (lf 1116999922052169780)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 8264979113515059462196) (lf 59927477723149) (lf 59927477723149)) (node (lf 134154714497220) (lf 130857722298476) (lf 134154714497220) (lf 134154714497220)) (lf 16980549813)) (node (node (lf 94568470126724) (lf 131953878499386) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564839) (lf 120955406614536) (lf 1564839) (lf 1564839)) (node (lf 1135030266232471708) (lf 7231970441589584003104) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17114800321)) (node (node (lf 121506840682651) (lf 7895981166252251250712) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905906333) (lf 8191048000041778364428) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074083391570215076) (lf 120959433146436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375425)) (node (node (lf 55528894341157) (lf 9150539910550412492830) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 130852219371546) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135037413930598572) (lf 3359103))) (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 8412670166292385923136) (lf 1433647) (lf 1433647)) (node (lf 5839167513) (lf 108861986488346) (lf 5839167513) (lf 5839167513)) (lf 17114816747)) (node (node (lf 10268893319) (lf 16644636792) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 8191093033839028895752) (lf 12953526441) (lf 12953526441)) (node (lf 1144036915530088606) (lf 103365099356196) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1144052859925168320)) (node (node (lf 10805829787) (lf 8265006119719660945432) (lf 10805829787) (lf 10805829787)) (node (lf 12953575611) (lf 7305649320498383061004) (lf 12953575611) (lf 12953575611)) (node (lf 8121098343) (lf 130856782774366) (lf 8121098343) (lf 8121098343)) (lf 3162443)) (node (node (lf 125906229436549) (lf 1080973873006903336) (lf 125906229436549) (lf 125906229436549)) (node (lf 936859236700815496) (lf 108862657576996) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317913796782) (lf 14362894422))) (node (node (node (lf 10134560903) (lf 102265856147496) (lf 10134560903) (lf 10134560903)) (node (lf 91882494649641645491191848) (lf 1117024662405972080) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6376087579) (lf 8707745992987516633114) (lf 6376087579) (lf 6376087579)) (lf 139105067180253)) (node (node (lf 828750302635278472) (lf 139653010145376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026797) (lf 8781442887394336833544) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025113761) (lf 7231970443788607258660) (lf 123710025113761) (lf 123710025113761)) (lf 3260685)) (node (node (lf 53328528777241) (lf 8486466127796380549144) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806208974138999439392) (lf 7305703363693911605260) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 8255299691) (lf 8707863098672456384560) (lf 8255299691) (lf 8255299691)) (lf 3277149)) (node (node (lf 15503581351) (lf 9150611973642008690728) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 107763951239216) (lf 7449747535) (lf 7449747535)) (lf 132507192107185) (lf 1008913530189774888))) (node (node (node (lf 110512261111941) (lf 117659287601196) (lf 110512261111941) (lf 110512261111941)) (node (lf 1080969475564880040) (lf 9150666049822886068324) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441861204) (lf 8707601881097975398432) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1720444884831944766)) (node (node (lf 981886983818403986) (lf 8486204919017992585240) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810925) (lf 90169349013516) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 103365904662576) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 123705863938201) (lf 7084324429206577840156) (lf 123705863938201) (lf 123705863938201)) (node (lf 680003) (lf 8781541968785162420236) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 8707854103567829532742) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342701)) (node (node (lf 6789194545579406164104) (lf 7896161321232462676012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 102157552558725185994768402) (lf 120959433146436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859795) (lf 117661167542358)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 954873084245606452) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151175) (lf 8117288053041151606810) (lf 5839151175) (lf 5839151175)) (lf 9298276040562678857908)) (node (node (lf 11745353863) (lf 116561118134336) (lf 11745353863) (lf 11745353863)) (node (lf 1515577) (lf 6051225685288554807304) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 8191237162221244547104) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980582625)) (node (node (lf 103914654638221) (lf 9150359763266782461976) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401632412) (lf 87970325725196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449927751) (lf 114362497499206) (lf 7449927751) (lf 7449927751)) (lf 3178821)) (node (node (lf 95119098552483) (lf 8412490009113151242280) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736546106338197510) (lf 103364830920736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826572574823) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 1008922878186094676) (lf 12819243183) (lf 12819243183)) (node (lf 8120967253) (lf 130852219371546) (lf 8120967253) (lf 8120967253)) (lf 16846119099)) (node (node (lf 10671546503) (lf 131955623329876) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 103363220307976) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 120957285662756) (lf 53332690051105) (lf 53332690051105)) (lf 3318163)) (node (node (lf 12819112095) (lf 954873082366558232) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 8707601870102859120652) (lf 12819325103) (lf 12819325103)) (node (lf 7584129065) (lf 7674728336952530599984) (lf 7584129065) (lf 7584129065)) (lf 3211601)) (node (node (lf 8412526037914533249156) (lf 8412670153098246389800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647235) (lf 129753378816036) (lf 647235) (lf 647235)) (lf 7584211053) (lf 15302418532))) (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333661736) (lf 9150548947436481200212) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846135515) (lf 8707800036183045177370) (lf 16846135515) (lf 16846135515)) (lf 16980549853)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504349) (lf 8191237149027105013768) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304993) (lf 7674728330355460833316) (lf 15101304993) (lf 15101304993)) (lf 3162395)) (node (node (lf 10625756950164884652056) (lf 8486529178191163850776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171361) (lf 8781442889593360089100) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 8781641074365243818044) (lf 16040943843) (lf 16040943843)) (lf 3277151)) (node (node (lf 26940786647049) (lf 9372026945722454507560) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 122057602613296) (lf 1712209) (lf 1712209)) (lf 16175177937) (lf 878300894926897196))) (node (node (node (lf 900812293645844612) (lf 131952938975276) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916265447589) (lf 6051162634893771505672) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441811996) (lf 107762877497376) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114718431)) (node (node (lf 33537319477275) (lf 8412426949922274918424) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899516968988) (lf 107761535320076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162274341) (lf 120958090969136) (lf 59930162274341) (lf 59930162274341)) (lf 3391797)) (node (node (lf 8265006124671624773784) (lf 9297969746852769595420) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1859779) (lf 8707863078881247084556) (lf 1859779) (lf 1859779)) (node (lf 139104396091627) (lf 8781650092559614853200) (lf 139104396091627) (lf 139104396091627)) (lf 3482023)) (node (node (lf 828759099802173576) (lf 8412679162496524402732) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698602707) (lf 114362497499206) (lf 14698602707) (lf 14698602707)) (lf 8121131061) (lf 1008923977362178134))))))
set_option maxRecDepth 524288 in
private def p26649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc3b9877b0eae1dbc3c68767078232b40f3895d08f611f46518407072e13dc21f854c99e3191c65686c915d51bee5e483db078a398c6788cb317062bc41a6820b01221b643b086fb03ce097a678cecb17920f6c678820d07860f042bb8ec90ee62cbc5be877b0eae3a22678c20d1cc60f6c12483c50786191c6568b7d15d60d3404886d90ec21dd437d857504b6097c27b823703ba077c0538e1319e13b2e76384b188b6133c25983f509621a342474ec9878615dc3ba87610db20572734c3f90bf11e260648164865704ac04c42ff9cd215da17ec1e71b4d0aae01081bc815307141ed83c507820bf417f82a306560384054823a82bb0f1404840e381fe0d341e283c104161e2436c86d10da61d843c5878d0df61b7c372825b04be0384071815d038a0cac05482ab04753b1e5e483d317953b163bd86ca9d8700dc27c86bc9d83132423c4ebf816a38fa75ec0c900dd3aee09984c31d7303240af4eb7878210241f584791d6b1bcc39f4e5f8ede1e3439f46f9806e397c04746c983ce0d34064825f0df201c63c386c900df01c4000806e9d6710247064eb185320dc2757c25f1d5b1b243c386f89d4f0de4753848e9d57103c20685609d531b5c38481669d4f103c2068e9c9ae719fc6b94ea58d6e1ac415d83709d4712bc060842e9b63370427c87751b620e0a739c1cb048d12c625880a107f239ca750c05501453a7e3a386eb8e2a1baa74ec3d10ac315842af85f89d3701240344e99869a058a709c017004208cc0de4d739c2612ba6b8cd7d1ae60f746b84d7d87ae0f546be4e9789ba0fc274ac1e700d5394626c8e508d0f1a1c2594e938cfe16e2748c60b0ce13a3e31a82ca9d1b0dfc2fc4e8b80760262744c4c908f53a1e15c83709d0b13e41c34e83878a0f043b687750f161d8436f86d901c200140494e8189c238ba73fc4e107e939f631d82ca9cf7026404e8041045d39e60508017013139de31e82ca9cc313541fa4c038e2a1b6a3c4c3c51cc11d4e1ea8c028e131dec37446f38f1a1d4a11dc7090f121bcc11d47098e120a3a73ac107098e11ea739c05d085d39c6231842e9cdf3974736c017014139ae26683ea9cd31dcc6de847a9ccf116c33f84d109653996086847a9cc701540504e618212024272fc6db0e2a1d1c1f54e5d8242026272dc02f011d39661f5825f1caf390c3a2476b8ed60e1a72ac08d0da21b4c3c5878d0dbe1b1c070800d00d5394e017806a9ca319fc2594e4f8caa19842fc4e4d83c237323acc21904e10db671c875886b70d6c1b6829c9c9736542bb4e4983ce216a723c4c7099a32a26e5c02f03ce372a722c6bb0b5a1ad2721c7610df539060a084b09c7f01fc03e82bd01a538f609e813f053938ee26583ea9c731d843ba4e37857a035a2d3c5a707a138d605e842c9c670afc0ff4e3185660a1a717c5d907e938b65908105191d38ae390873e9c5300dc713c08f1c4b0f8c711c6db0e2a1d1a710c3410591387e36a806b1c3b1e1c3644e1b8f1a1dba37fc6ff04f9386605a80d29c2f042c621479981ba0b123cbc7990f2d1c863c687209c2b1cac3b64e0d86e600dc706808c9c270304708c3f9085d383e1b9808f1c1b0e14705c6db0e2a1ca2380c7890e011c363cc870c971b04145c64705839e14b2360c6c10e090c3618682af0c2e0a1a704cb1f169a04045874e07855e0a1a702c15f1c071b4c3c686e48f032e2c0828bea8d871b0c3c085ea9c0313a429646ff8e321e4c37f47078d861c1c1474dff83ae16ac29746dd8dba1e2438d4dfd82162e126fdc10501fa2e9a6fccd03042a2d0a6fbc21719ed37d648f843f1229076e0c481da9be70fe420b4df188c203ca6f7c635059d37b61fc842c9bd718344ad4de98c2619c46f3c5f30a21379630a86709b3f0a3c6cf87169bc7074c278852a8a3317b4289c5f50829036628985ef0a31034606c829501a1378615f8ddf8c1e18926eec1211bb7010c04c4dd9857a07fa1acc36b06b20a723b5c7270a8e1afe35f876a9baf08a44e8c041013525766e08dc30f371dc43bfc7870e451bd60218394847308e414786f30f121c221d3c37b074d106e021809a8827104c2f8841a8cf3086c04d4333866619e411c879b0efe1bd2100c1cf0a5d07ee0fd82930401256e15f8624929f375c4a7895b086625724e6c2c10c4927166ec89cd13a210cc4e24dd99bb2271c21a89bc9bb310e421f89ba9baf37544aa84351291375621c843f128d374e26b84b49ba3075c6e7c4e90a55373601a82071b97023c6e4c2591b8f1b4c3c686f69b8b0284051807f00fa03041a282bd1b21370e1b984f900660e1a35ec08f0daa1af439183869b8313e42ba4dbf8dae36f63bd87569b770dcc27f8039070d36e61fd85f89b6f184c2fc4db58062078c0354db38ab20f426d8c7610e4d36be2f183f48de31d843784dad8cd217e26d5c46707a1364e01a8d93011f021c0474da983be369e027806a9b4b00e40f084fd0335368e03f807d1b430af40fc472b8f161caa6cfc7990e0d36760f8807e9b3717541f94d99819a0a726cbc78b0dbd36563ba87610db1364e0cd86d50ddf1e1c3774d91839e0a72166c3430c760b3253cc1a1035e00aa4edcd9114f214fc4ed4d918a6214d44ee4d8f839e14aa6c6c43f088a10e44a58a5b017210b26c5c0630751362615082d506a106a60cf81a90055) (q (ReplayFast.packedGroup 6 0x10410d80969dcb0ff40574ee3875a016c03e4ee1817602fc0154139827203dc1658e8f0bea17b420b84949dbf190c2bc4edd8c7217e276dc4bb08f13b6630c85109daf13dc0cd4ed59c260e1a769c6c50e560e72768c6890d651c3e38787189d9f10241c24ecd831200aa765c36f0bb609da764c5771d8f0f1c23d4ec58a0a14342fc4ec388ce394275bc60d09d21442759c67f0d6d3a4601f805b075a01fa00acd9708a2038400a87369d13147c1cf4e858b4a3a0e3b087329cfb00f40f8807a9cf700bc0464e798482028a706c037070937561078e5a9b8b09040524d8980c2029a6bec63b06860b2a3c9c1ed03ea0a723c8c06101411d963b287690c951dae1b9876a8f1b01546e2478b898e3ada38ac3d30e291e1e1e983e48f0b083436f4783810e3aca3bdc3731d851de60438e0c8ec711146ea438586e60e121c4c37307110e0e1b98382870f0dcc1c3439b86ea0e6a1cfc375073d038604480e0873b0dd41ce471d86463622046c0870119024604380908127021c049470b8e160f4c6be47118e3a1c4239cc78d0e711bb63c686ec88b31d8c22c46e38ec61b8a3b4c7930f211c3e3c9870e8e9b1dec3a6475b8f0e1da23a5c7870e951cbe3c3872e87ef1e2c1fb47378f161cda3a7c78b0ef11d263c5875a8bd71e142f5473b8f0617aa22cc74f08b10fde3a483f687931cec1e447398e720f2239bc7370791399e08980989cab00fc1ca4e35880238d21d4c37b07510e8e1bd83a29b170dec6c5440586fa10121d2c37b074913d61bf84f487230de41c8439786f20e5a1cac3790729374e1bc8dd28deb0de437a4e41880e12423afc77b0ebd384e39086c69ba70114207850d072d2bae22f8aea9b8f10841e4839d0e721e343964db1847a076a3bec23d05391d863b0877c9aff0de41dd83949ae7116c2698e409ae309042db4cf180ae33c238ac0870e2933c602c829c995b147c2a24ca38f3615d264cc1211d151c560178c988d9f1c543674c99811a1b6e36d87150e8e0f92042c215196d020e04180170109319e26d83f49897191c23d4c23809e394a60fc0c90992059a0e1c04f05fd06ee0e1801b0375306e02f824301452ff6309867096370fec2364b13828a0a72575c45d0bf11af601b86bc8e1735c41ec83db1afd0db61b68578815302a45e5428f851e1c7438540a981520f4c5754b0d8d6e3a4435c46e18f1a1b82374cec50dd12bae2e78c0487270de41c945ad88ce05242d64aa995522c8c589810116c92aa655480fd0216312a554cc99020a306a36fc20f168902a60548bc907b21b7c5f6477583ce01ba3b9c6c70da71e34369476f835607ea3b3c0c901a220b23abc37d07a11c8e1078d0e8e270de402283948df700bc17e46df81523b1c5e480e307b62fc2364c7570ef61c92342c45b092116b6079815d803e0282054cec701522f240ae83d907b63a0460a44d78c8e15da25bc02f03ce023c6e3825e878b00bc72a415d9d8e02a426b8141014a028402e83f5078a05742d68463085e374a1e2c0a90282028402e805f014a398c76380a909ae09241ad818301aa0a44123416189ee06fa054c3c501522f241ec824902c203ec25b8109021a39ec5bc44b781f632a40878e7b165505860548bc907b234d47638bc907b20f6c05483c5041a12dc25c81611a5d12de25b83f5041a17643428d828d0f1a0412285b88d0b13240b044b7995232c4657820d02c212e471743c59d8e136c5e48ec701520f641ed8e2f18290bfe064806881533b1c5e483db049202a407d82ff099e0f1473d80fb0962119c0a480f301ea007c05680ab014e10bc12284b70d0a0b2a17fc24905fe0f1407d86871cf612c6258810901fe043458a468788ce052407a84b30d0e39f2258c4b1021e041c58644b19652040c60f43c581f60f1425881491cf112c625880ff021a318a258ccad020e308a1e2c3c5195a043c59743c5821204345be42ff81f6116c24882ff077f35cc73342ff975a03fc2588149172d05861e183c10c8e0bfa0aec0a50b5a12ca054cec70152038e26a8e2e81533b1c5e483db0df602a460b83db01c613546458131029205741a6820d078a0f0c1e083f10d9215dc3b6876f0ee21e2c3c687870dbe1b9437b8723159a015401d8ea1076208dc12b81dd00f603140b083bf000a038461f43bf89920efc7428d6a8d93191c699415d841a019c678820d078615dc3b7878d0dee096c11b80a3002e0caa071c13101c632cc5c181490e25038e098820d0d92052410683c301c6191c2bb87750ec21b640ae8b0a81c72df40718c628d9304c41e18b2f195a05243238c231d0615da054cbc907b6305c7638bc90df602a40a5814d07b609241e1820d0ece0d3436487730aee1dbc3c686f7153a015401d8ea1046e095c0ee807b01a60a4c123477397920f6c76387670d92133c22d8643091e101c1f88a9d076208345fe83c3077e36c2364c20d0d911d9e1ed8bac8153133c22d813107b605240548cb317061c4e0718c66815308341ed83c30ece190c2bb8ec90eda1dbc3b98b2f16361e2c3c6877b069a1b7c37b871304b602a412f4767824e124a37dcbc91d961bec1ed8e630142029400b8023046e026c101876719661b2457847678136080c1e183c119e215dc3b9877b0eae1d9c5548e8915d51d9e1e185770ede1e3437b876704b70d3412d47678786) (ReplayFast.packedGroup 6 0xf8a4bac97513c20bac4f45077841637dc6814b5d99ba2d72830d06116ad27b683b89ef13ce0b544f65077a0ee27a417089e2a0ef0b6c17689e09dab00cc76a9072a0eb02dc059802aa0e700cc0345071806e023a837c5ab074d41b60918667092d41ae27c8386a0d3174c80d4f5b806e3d6a833c0bd0055419629283a89a7718741444cc7842e08546634cdd99ba34ec1088cd299bb082c1038cdca0c7081459f4e0f90f221dc21c8880957302ec0154a6989820fa61ea83e894c338ac1f2492183ce078455c491d924224742b5891a94bf0f3c52cc5d30b211b06360879494ab1c343c74a518a8614e452a494f806e383a031c063074d1d8e4a7876314a210ec21b8a6094a3297c2208a688ec7110c3b1843d14b1293e8318a51149e150452b4a518a7e150c5285063936e26e429e89b2a0c310845ad505f8ba21e1a82ec55107ae1cda82dc5cf07cd416622783d50e713b0622881011d81415e7119036a0ab1b54369877f0e7e0e141f184070972125a829c345048d414626383e2a09f00dc7fa504d80763e5a825c125043e0272824c2bd03f9392e7258092a08f00fc1d6878ca08b1024364c3850d9211e2821c1370141410609b8e62a07f388c1f34139827203ca81ec04f073940ee263840907c640e67158384a06f00dc04650358b5640ce0eb852aa063119c07a502f8056074414e46318c6218cc1e8502d802e00840e0502b848a04fc0524d95806a13ec6ca46bd86e61af2814c4dd07e9409e03080a2a04b18a433a435386520d4a811c3151c61408681089b9136a14cc4d95021a042150429d8a4ca043295429a8a50a03f0f0c3a083e4a03b173c3c3501b8ab2165280cc45b07a135fe0228d7ea02f175c2db501587ae17141f24fe786ea3f9a809c51f20194046027900f9d121714805500d8a8e1afc399500b9fc21e1a804c10b1fbe3fa2803c3490d1140162028f38a007190c2475001808219e27ffc14103053ff61e785929ff701741ac4ff99fee388c7f44ff7805e3fd6085808c9fe713340e18fdd07c53ce62cc85930c623ce27f8c14101413fbe2fb85629fdb15742ad840f081a17e27f5c36f04f13fa626583e29fc7172c7f14fe79d1215441e44fe58e7a0f827f1c0311ebe1e1c7eec6cf0e8d3f6e33f84b49f9b3f341cf471587a63f7438a4fd98cc6123a7b4c50b1ed135fe2858d7e9e7b0f4c0178fd91e7a3f6a7f0c72f0e813f7e711808c9fb7013c363872d1fb53ad675a847e9fbb013c04686d10daa1cac70e8fdb873e14e46114d958aea36540474fd9805e3f5e3c38fd59c46023a7e9c4510e713f460a08dc49f9f37141208e3d06d207bc1384fcd8a6a369a7e5c4e9074d3f2626884929f8f0dec74e4fc58566034a7e1c0331d9d3f061c387270e521bc4367819b001e01aa7dfc3bb0de93ef62e6895c9f7710247cf4fb98c86165a7dbc0311da53ed621084a09b4b00e46d24fb38066102476086c907093ec67be8faf829602827d6c4e90bf13eae23284631f153ea627681d103193e9e01c84ff07110f2639783c88ea33b043a887551b2e1dfc070800507093e9673183451d413e8e0a68e629f3f3e7c1c2478d80b60e9c3c683a49f43046c04c4f9f8d923bd27cec29b048d3de67bc8df09f37124c24886150c6217e27ccc1491cc53e5e111809a9f2b1d343984d9f9b3e0d427c9c4f303193e461fc84148dd31ba40af4f8f8a32158a7c6c46b08d23e2a73bc3790292119c05080a507a2007c11f8e7701f13e2e28085070bf13afe75f807c9d8310247604f8983a613c40c64f878c1a14427c2c0c108613e0e1ee87369efb02847be80a29e7f3cfc0494f818486091414e4e7d80aa39f27bfc14b029a0a727bec3450ef93dee01e80551b393bd625f8ef49ee73dcc0e14ed38386013c1ec84211da53de60a38f7787a239dc07b4f7588b6123a7b9c6c70da639ea7b8c291029d3dbe0998f6d88ae03827b5c05d00be0a72744c3db1d112c4e0a38b129ed308740dd4f67804206fa7b2c37b1b653d8e06888149ec315646d54ef98a163be27afc1e31b4d3d7601b84f91eb73cfc0464f598452010404b4da59b4a1bc43938ef29eaf088c04e4f55840e023a7a9c611050d3d462108f489e9f05047314f4d983638f47314f4b89be124a507c51f141d3d261ed851f07353d1e01b8f45840e3d0e27e8f41811e3cfe70583869e7b1b4c0474f3b8aba3ce62ad85f89e6f186c1454f358e5e1d52799c421073936b61e884930aba36b2798caeb0bf215741e84f2f89ee0e1a796c37907a13cae33185969e5314ac793c5f708593c960ee806a9e4700940de4f21856a0a1a78fce5b0ee6394a6c9c00f1b253c76101808e9e3704dc0534f198a02141c1c58aeb092a3c5e2c183d09e2b11a42fc4f118ee6023a3abc6690cae2bac3ab85f89d1f0cfc74746fb9e221bea789c77301193be62ac821d1df13c463b98e5a9dc700fc7714f0f8f2601ea786c65d0bf13c2e33185909e130eb42858e549e0f18741434f058446106a781c0450a160e5a780c6bb0d7218bc3444eff868618ec3444efd9c7a0284052805d047e0a7277dc0a100ba0a7223ec64308f93be62eb85929def18747184ef5889e11e26ccc0cf1b313b6e2278eda9de713f41c34ef189423bbe3af87309ddb141c2cb8615072d15162a581930a893bae39586c49dd300cc3bf8ece9dcf))) (q (q (ReplayFast.packedGroup 6 0x8fc3c8805503ea2ae403b83a7074a03046c84ab983ea409c11f823d0f220dec8a680550f1a46cc1d48de3157147ae1d9807ea3d3088489751e782163bd28f2c591079e123a8f1c3d70b8a0f828f0c3d323bf013c7e65199a33242028eec4570e6d476e0dd902d23b309a405151d7809e3a228dbc1ef236d475602a8fb0a3a7132c2628d2ea3a302840a28f7c8947128c2dc51cf8812253a251c673094537c60a480a0822f045c09b815d1be147360f9807aa3971b5c6de8eda9e2b11ac78a43e9898a0fa28e4c385238f38ac1f551c587aa40ea8e1c3cf0b2d1e2e827810b0da61cfc3c59116a2f30f5c8bc51c1a07e02328dfc3bd074d46f604783d70db546ee0a080a49d0b147c74251b9803a00a40dc51b784fe06ea8dac5ed0be614528d0c0610f2246cc1d44efb9c7a3bea05fc2410ab2468473c85b904e609d405280bf06920adc6c851b381820a728d8c31b01ce0c828d7c4fd232546b615b81fc957301543c98077157146ae8ad873ca3530e1c778ce2b22d9392e10b8e4a802b022400a497587b23bc216fc97505bd469e1e98fe88e2b00bc38a4d95842a36528d2c03305fd44ee18a913a828713640a1507785a641da663c20f198d37de1078df6810b085c04251a38bca319a8d0c241202d0fde01c8ef286ef0ddc1fb50d9807a4362836c4df20d93b0e09d8ec29947328c1c35135829a0d1c053430b861644d28cfc043072534ee1598d3aa047185c811519da3320f928cdc36304f146667158386a32f198c2cc519588c2045c2495193870e38ac80a50cb889e1282274c4e91b1d39062e590ca9c1b38347209036a323010c04b518f875a39528c6c3b11ca941ce0279072a3170f4c85f5189822a03ca8c3c22b0135461628f85a4a307130c21083d90941460626783f4a2ff178c1f94d9d807a36728bece6320a63a828bdc51f0ed545e601b903aa2ef147c5395175899a433a8b9c22f083542b601d805b215945c62e0916fa0ba3f9276dc4091db5120e24183d09dd33ba436a516d87aa12f41f1508187aa42028b5c41d089545a602482fe8d87113c23d464b8d861e3c3255167841e1dea8b2c3d11d1b0df47465109a2121b527bcc11b08c2026400c801d1ef1458e019903a9f7311ec2a78fb8a2c308a42cb515f87560fca74ec379081a120474e515d87ae17041f2515b86ea113c1ec8736a2b3013c7995097809e1b443958f3288f311e41ea8dbd212d455e01f83ad072545561fc842aa2a70154731803f07620fc40b8807c9f07113c7c151518aa216fc2ba514f8b961e1a8a6c0551cf13a3e1038092860b0c147474ecd86f601947664f3387b23cca8a5c0b901a516c62d883d0955318b432544b189622aa28a4c6170509451e31682c4a28b0cfc1685143867e16e233ac7970ce90f9e71583e6a283199c2494df38c3a37ca89fc4f71eb544e63089138a27b17441f2513b891a14646f25139856a189289bc2b50c220a1289ac61d1c0d44ce2f091318cca1652897c66f0b2944b61bd837d21191ef63de802aa257183c4e641438d06050c2594fb5889e3ed2894c10b0121449e01e827f03e606e2892c1252221448e08d8096a243082c08780909eab00d47aa511f811e1b4c39f90888cdb19b42fc511b88b6446a88ec0fd01190f1604383c4a237133c2595119840a431a888c0412221445e26583e6a22b0104112809aa2270d340868c1ea223089404b510f80be091a886c7411cd5442e7ee83eaa213387475e50eb809e43ac3c34e6f828239ba883c2b30505441602d807ea20713341f05101879a00aa87fc241204d43f63088e30a1f7306c7e742ab802e0aaa87cc0211bc60e9a7afc0311ebd43de1ed90be9d0b0f6c74290bea1eb0ebc879c05b074d43c61f688d2a1df13a429450ed9dd601b2875cfdd00d543a639f83e6a1cf1e1c7ee8c2284730c9411c50e58076026a6d3c04f1b4e3bac7444dc99b920242871c11f043e025a870c11b1d1504d6055813501e5437e1588282a1bb047c04b50db821a3a6286cc1eb031206e26dfcdbf0121435e28485030bf143560b68790a1a712f41f44d6d87ae0f546b64e4b8c8e15447254fcd80661cfc39e87410e421cac70e8fcd070d43461eb85c107cd433e2e883eaa19b0f5c1f250cb94c241aa864c22b0139431e1a6825ea18b01548614ef1809e1084778839ca1873afc731439187560e42860c3cf0afe125285fc04f073d42f6280850715d6123a720c0fb1c8142ee017810b1ee542e640b853f105142de06880c9104142d6060842c883317bc20c50b38192240a858c1370f2142be1d58392a15b0ebc03e90ab874a02e471f4405815a1012854c6150829424626680c921220faa853c6650b3142961ae90a383de09e27ecc45b09a23f626e5c5d11b9542860a08790a13f05243c8509d87ae2f4a84dc0d10ec52826021839693f3282422189f8a1330f8c1018fd4a12f1d0c1f14f1d8da63c7284ac37b07a1424e07e9036a1233f74037508f80c20e92846c0b9085d422e424883f086a21027b3c0171ecd42261eb85c907c9421e09880a6a10b13341f15083804a06fa840c4c507c501c603886d4a0ff0844049507d8242027283dc125012d41e6216876294a33b144bbc045072d25d617782f505c628524b9c97505be25cc16a897685bf25d416c82df13c527a652889b90a6e26d24f0c3d50982) (ReplayFast.packedGroup 6 0x2a862e08e671cba2a8c8b78ad28ea702a45e880030b9e1d4c00b80411fe2489c55b475397a202a400187531cce2acc2e78aa08ea739745e880a9158e000e1b98f4f00763264733875315de310c00185c11a09310e6228d591593131c91885c115912bbe6a88d8318863554260808908ae45c23a9c03b1cce1d4c2e78f4f06e6000c2638c3d1a6e48c4564c3d71fc91d4e01d8e6719321d4c2e7837314d21cf45c8808908ae4174699475399323d3c60643e1898e102401c903907c102a60548be1157a32643a98cff0b96000a3a9cf4f1a0102a657785cf0ea602a400b80411fe22b24913caab244b489453440a98ea648b403080a9244d48e6534922f9fc23cca913ce670b9e48bc550c3731542131c204808908a20f8439f92390e7102a62e783c307a6489c054522f9cba2a5a916ce5d0b9e48b40018ac6a45b3fc454c47538b9e1d4c001875319320f542e78c1b20560e046cc922d09820f8439f87211b7632fa3a9ce63027a48bc2e783c3244e00ec7a780550ea604fc92d8cc0a1d3131c874522f80aa3d3c01d8c991cc604f469785cf070236041d9813f24b6131c1f0873f0e4236ec6604d8180aa306c8158d9900f92bbe54d803b1932398c098813d0ba236041ea8aef097a0f8439f87210e7a1d24865842100aa3d3c602813f24b6330c01c8ece9b033d3c69a4aef9e9e306c81583811b023664916926f19dd2b9e6a4851f1aa92ace1eb83d515ce428457740a981522acc86ec22521b92ade55b922f15dd49c639f916ca4df17441fb877f1a6249b63a090d2a4d7147c2a350598c8e041c23d40038812131c1b98a690e7e1c8491c838500064162934c74114d1499e3bf874124cb29a45a752638c360a1a930cef7050e185c24b525f8982234209fc37b204e1e4409f8e3d205e075c92ece35075148b602a925b007a48b403d879103d638f292dc03d019e473272fce5f0af5061e0c38bcaa4b315447c14f6f8dc23dba91ec55107b61ce20c3c187247a2be292bc0331c8148f691e8bc2a4ab18f416752538a4e0ea28e4c409098e4722928c3d51c81493e8f0901ca47b48f45cd524d8e423f0a925c03324930f4c81d52478886152a922c3bd136548f65e8901f247a2eba3b2ccc1198a30941ea8764a487173c10690c6a483062c27a523d97a2173c5458e6b247a1cfc3908fc3179948f62e78e6b0b9e449401987451c862f141a6923d04b548fe0aa896ea47b08dc3a386eb0e82387406484cd05fe0594843c049210d48c60449230a477131c1f54fc988b63f22764c20d0c8e04347645239878e1c8437985678706159c23b501f8b9e407a0c3c187179548de2279182a46b06240df5233862206fa918c45120b945be04484c708a245ba535ca77087a29aa917c551244d3e7614c8f9ca45b0ecc03e522b86760c3c1b852298bee143a910c4ff244102ae055802aa44f00e427f8209194548561e983d51a951d4e1e987528507069c15883110505061e0c3921515f1487e01c903aa43704941174e5787ca395c12c52158702430e1d990c29d3317443c38e2b9c560fda6d2c29b0526034a5adc297029d20a60f981eb05391e368408b5a8943108425047658aa247722aac0b50539096e106825a8aa71cac74440eb817603aa291c1332429061e1cc8e99243e3a840c38be107323a8401d878d030e2eac1c080d9177e00e40f084fd10c60e1c03c81cb03f20adc3bf882911461d040ad90ce830f061c63d803b0b9613345d88dbb0e4e1dfc71c874107c20f0c6e082578406026a0c3c2370b9e489c27c8c691b7600e4104921b03c21c9c3bf8ca31b4a38e472186f10d7e1d041e185530aaa15440c3857b04ae06742a683e10a460bb42ff84c70ec9489e2e78e6b0e7e1c846dd8baea43f487c5a8510d8072174427e910d070d487e74c921f16422ccc6dd877f0e82488e2e58e6aa43f3a642e7921f244548967158dbaa447173c58e901f9b7600e427f82090efe407c65152218aa2328a90fce6b0e7e1c846dd8af6a43700e40f0876a9d333a6457c47518812114408087509d332f0c73181312436487c7cc8bab0ba21334735873f0e8e2e5437986eb1d323b04607521fa436398c0988bab0ba20e042668e6b0e8e1bac74c84e30826303c90ec40911753a668928e8b1d322fba90dce6302622e6c2e7910d0b9e133473587470dd613e41c18409179a44947458bc51d3303ec74c510d8efe443290cc33f048d485e01281b8a42b03fc74c5213868e0ce435a44d7841a135a0aec14902ba03e2908ce350055483e11b9026848b09140a680a6a41b417439e520b823208ba250c13308ae12828eec08923b9482627f82090ae93e6e7cd83d0a0a71e44829902681d70d04075814ea187015401d90c2a40f04640a7520580aa01841dc4dfd847e029419d82749bf737ec6fe8b909e4700647914f2580923c94155520386f601843c8902707a2374425483a8a40314dc46e4faf80ba3eba8ffc37b076e1ec28fec3cf0b293bf677e91fb8536017c7be51f980c21e4409e8f7c98c704dc07a4c4d989a040c0878c62989b31340828d5ea18316648608596a3ef04245f551f5974e043c5cf4e0b8126382c1c251f382062e1a8f6d1ed198947c611f813f014d47be03b80829b070f5c1ea8d8295cf0f5c1e98ae6a3db084468840bf8bae02fa7eac03715733f541f24077a04e)) (q (ReplayFast.packedGroup 6 0x1dc8f982030bc209e28f9c737070246841d980770cda1e4409e813f026e00dc5e291f31ccf2ebc7338092a3bb0b0c14e4b9186de137c0c247818f02040c0878b908e6f1cdc68f51a781fa2e5239bd1dd0e6e080c1c08ea1234207c473e823f047a01548a683b30f2202d414e833d056606ec6e8857d0752469c90183ff085941ae01b86d30e4202341c3838501f641aa8eed1dd23420e041d980770cd9477671187379736453439b8bcaa34f0ecc069837b05660f442be81baa2cb19a48b2466d844219b2139c273234d474608591f68b471d842d151c78b8a2ae2733ce670da93bee0fa805523e23bea8d6c1f500aa028409e91aca36f03e40798115059546b602a8f7ca3433dec042914d17a22f2c8d08bc10b8a178445a51a1806e46bc5e9466d8bc2192a08ec6670239196e32d866c9a4b349410a8cbaa3272e8c07e8b8ea31317bc2b15185816a45ee15c80d294af03e40964a5393d2295c529853b136d44fe0858c0ea24f10246074e319c6206e2882c1ef03d20a72860c4fd177d41ae27b8407218140161e983e283ab40bc0ea829c9fcb042c5f54f83979a3a160858b9a9c472f141088bae9a5b198c8f24ac58b3247f456284929a5703245d54d1f810a2f42686d0950771328e11085990cd63ce261dc4cf1b5d306611090a6959b1cfc8424ac581f644fa342c4cf0d092ace0828c1891473ff48024759a38e0e1a1aec66f0b2d0216042877a867b0d6413c4085810a4a0a0abc33d0b7102163bd8157010a15941c08203251e39f47508e63016a08fc069912704fe0d748db84ed0a1e17b430991b105a20c6a393c3af2209192e1b2827884e7388c827415782ae2a2a135c0f7015a17e20abc7591b861ca436781570c963d743bd80fb021203f4101826b014a028c00b80210092017c02e8e5303ba09c40dc833b1fc909ae1208bd30406370c38f872b0e4e38e427c83810b7e4a248eb8643178a08fc11e824104d6236c8528dd123421daa135c26b06422f245c3827f00c247420abc7591b861ca436784f90aca00dc1c080d90c963d743bd820302ae236c2df88a3014609d4139805f2359228e1208cc482af22cc1f688cd02ae056403488a3009209ac051476b87720fca3b2c10b17751d665e58a8b006e1d6432584f90b96370c7ae91990efe03f43a083eb02ae3b5402480a7170e05245e74759848200dc27c919317a51cde266909d1c51192e0428b9a86c707d471e408586c63a841b1805523e208f494c80850ef60d8c8a682150eb233140ee8077244102161b1914d047a01548f882690bca1dec7a78055006e021c1b98215198a021465e855120d636641eb871f00f61cdc3b28019089a04dc8c4451d89fe2eba1b1c3630bb64a5c3bd4455a056306c77d436397a600dc1b184538aa213e42df8ca287bb11b41e8436384060d8c22a8453159a0f746964455842e080c11e823f198a2b3468883dd187634b21eecdc30efe1d0401b85cb0f0e4944693436384060f741b1845386de179413a4363842e0f7481384531a3e2afc561917b06c5114e1ee902723761c2c1018215042e154401b808706e613e42df838719821c9c38f8e390d7e3e0c22a873706de4a24229827103ba1dac2a6851d0bfa192a1eec551042e08541018037046e08f411f8ac507ba2acc27c85bf070e1c9c3b08d0d07b64612686cd09187734ac77d4ab38aa22aac65d85bf1d090f7611b8ac50aa2085c10a8203006e021c1b990a10f2204dc27c83870e3e2acc68683dd23ba3e0c8d18c3a9a1b428494d8d0c956733045598c24a53747e4695c5e521492b1601b8d2b09f216fc1c387270ec2347c5618ac50a3e061a68fc03709f20e1c3bf87410e3e1cac8ae91d71a3d34ae2a8803706e642843c8813709f20e1c38f91931a554a666cc8e7ca52f40ac60d8241040609d41b48efaa443488465d5251a142409c12092511a6d4a568f08786a2f713e40ee917aa52708648db5291830e4a1e3b0874522b9331610a8cc48eb3080c943827886c70d8c3ac528f842a2eba946c123063938c630d8e30a517147c69052898aa216fc2b9528786c60212942c44f08ed4836906915ca507085c5e2527d9c3649f27a0c4f71e814a0672d8a8a92bb15442df895ca4ff0bb4436527d8aa217042bb527b8aa217042ba52799e2a03e281cd03907c9392e0878e4aa4ef10246944e0d8da61c84706527585260352939c037091e124c20380fb1c1549be2048ba6823b118408e84929eeb133c7ba400380062f0a530c5c107ae2982918c5c1237904fe02a925b007a3d3c09f46c3897e1b0a916c3bd1169489e02a925b1e9948961ea84c11c51000e001916717a137062a885bf1b81488627c917b806e16fc8bd4d2b9a562acc61c417f86ce04540bf455786fe062c01544558aae115439b498b8a82262a8b8c1d70a5d45be23080f8a1bb08dc0c3c3d7030d407e01b8e409fcb0abc14e4e678efe0fda35ec4f70d79310e1038cc295df03f45d54ad78082437256ac061074e2ade81381d720a502a60548e668007000c5e54ab387ba4772551c141014d061e2a885a48007061c57c8aa300052ab62e0922095472f0c5e88aa30082407c5d74aa397a2173c01991c91cba2f32550c1310f211d4e117907c8153005c8214003830e2be41b980a917a2000c559875315ae1704550801700823fc4556922515a9) (ReplayFast.packedGroup 6 0x283650686d49d1317848cb4e7d9ba601141cb84f70a0a15cc57590029ccf0e646bf4e238c8611fa70ac02f1fe5369e27b91e483db07b48ac4cc395d6134424786b7081a19f42fc4a3b857e07f2518c00f15151d7e398875f093d283e0188a0e944b013c1ed8fe6941f078c6d3499b86ea113c1e4c3c922b1095e01882568f27147c2df81e309f6403487b477d843e046404e4737809e078c8768e888ddf3a2470a85748dbb191c23f454589d6158a1a7c44f12e909c630b828a84cf003c548425783860854788400f801e1cda0b8cdd717f5003e12b800f1ef60eb40b88bc884033cec1ae41718402095c0b8800f03e239f45e791d505663da45e84171959a05c2100c17122ba1d143b085c10a3e437475041f580023cca0b8c2571796032e8a981f4801f003c39b40b1820600d483f400f80aa003c8f880b1007646b43be40b18162003c8a98256816315140078f4f01622ee45668bbc8163003c0b8803f1e9e02c475f8b4a816301545e580a30b8a147c1cc805523e205448a68067049208f46cc852f1e1e01ec058813d04c2099c134899b141e28ec4b28211064e0aa41a786dd019505c600781711e9e2fd45668bf8801f09c4007904d198609c47119047176e003c711841b043e411c2df8271007601548a6851f0dde3ebc6f88fa31cc63a841648793040209941318a3100f628ec8838a2505aa32da377c51f0b7e1bba711d1f704e3003c01d904d02e201548a682711d42398c87290ad03ea08f4130826501b214bc03d8e19058247cc68d427184ae411c1388bc88e5f378c0c68f27075109c6007803b209a01548a6839904e2106c10f851f0e5e399c7d78df11f46398c750879305920804132826300f6441c7118a311476289416a8d0e9ccf1cbc28f8399209a1bbc711c5c518151cbe28f841b043e376c1cc803b209a01548a685bf09f61cbc6f88e631d4204ac100826508b63cb4539874f89d6158c2f685108e5f16fc28f83990ddf106c01d8055229a1cbc05382010dde01ec13788de8e5f106c101914d047a14bc3a746ef9bb60de401d8e19016a0a4c148814f21c20394015818d0bee17bc2768415072d09c61cc90c3001f003c0b881f5178d003e0b88271001e066e8238afe801f09c45808ea1001e066c138823d047e2c0c5a88ebf1f5e1e4c7334271975e09c42a2c171178e411c5e442718336003c5e586ef00aa029c2e2851f0732080c0b8914d0f0e1d1439e86bf0e5615147a48bc7007e1cbc138820100f21d6e21e882a8ddf0e648a6823d0a5e171428f80350f0e237c39f82690da6388c3368bd083372f2c377819b0eb63a8275fcacd160d1d6e823914d047a14bc5a485c50eb5066e5e586ef1d7e411c0cd8bb69d7f2f2c1eb8035238d2b362e281ed1ea11dc6566808e84030804297807b052638623adc51f0e9f237c132887c8ddf05c48cd8aff02e23e7c2e291bc833717140cd40778842460c7778f48801f45dc0fa800f175e080c8238055042a16fc27d86ef00ee029c5a483d70a3e2c7c01f827103ba151c35f8745220509c603d918504e11cbe01f8ebe80ef16fc10a823700ee2d22377cb4b03eb00fc1d890c4801f45dc0078bb9166216fc823819b176d07b6397926883370f5c55c80010f0e3f8474440778a3e4a42007d1770aa201548a6874f03ba07d40f68077040216fc27d8bcb0aea1db43b887770e561bbc3ad8c0323de029c589800f24d62c02007c0350126066c8c9800f1d1147be1308269141e2f223a7c03f00aa01fc1d680a309f616fc11b8bcb24f61db471c874f0e8a061c8f1851f099a32028d0d1a1197145de8bb91ef23ef05c465c51ef82e2468610a8b46a2ef05c47cf917717ea0f5c2e091ef09f649ec3bb8c03011e46828f7cab9166945de8a68ea11cc608f48bb83af21ea423c8f7852b017217dc21684a707e145de0b88bb50aca03642f2914d1d4208f429781710b7e45da8f9c4fb0b7e2754539853b14ed45de5f984fb22ed46be3ef81950fc546860b88b46a33705c45fa4acd8da62b32711ce23011d3e7e57f8efb806a2ed212bcbc702e3095c800817084af095c5d74aad87da299a12bc17104ae00ec02a90e51d163a84731826102d201ea3bec07b019e03343be8ea084af095c39bd14d17a5095e0b8803b00721cdc02a825721ca3a2c7508e630406098410f826501f608fc03d83f5016a3bec7bc8f9908a600e45564efb8256133c0a74a71807246ba12bcefb179605c401d825714e13bee39b8bd0955b304c6078bab224e3e7a530ca611b7529c601c8aac93932724537854314e1399e2f082030679283e2e28a0e941b1dfc1c44a0b88122c124cfc3d707aa2e024c3d10701051cde826817195f205c468f43639416267c29d8a0c82e31cdc73189871d4208f42f18daf02e605c41018efb04f105c639b8e63130e36bc0b88e7d0bc640a4820803706c61e0473343638e6e398c4c385e31d4208f4110836323353eee8d88128930f347c39b8e630bc646841c091f30e6e45fc8a68ea1047a0ebc29785e3047e3eec71191f71f3237ec04581290702104c5e68bd31792102428f89869f7747cc7dd8f99006e37ec7334fbb9f762e6a8fbc3650cda30643328deb236a3b427ddc0371f062f347dd8bcea3e7468c39b51a19cfa07c410e80b522f609e209fc13d027d1cde68f8737070246841d991f906d2)))) (q (q (ReplayFast.packedGroup 6 0x3082630c4c11c8d314e5f78cab01fe318260ecd5d183a327407f8c529abb35746248101192d3076086810718393afe07d8ebf220e40c45268781012e068c01583cb096523a621f88e8a5770cec0a74a4d85662932929c06524a545be2f283f494eb06240de47818f0229d457e49db93b62f9206bc17b01ad3f161b78fc494ef04bc8b7812694eb1e0457981071609293614385f1015d276e0878bf693af03f4614498f931e14d44b849d393a6276c53b89d714e926ce95d89b30a7229324d9c9b3257714c429f89b4a573017c05052b780be08f4053433788661eda0e6c2b3066e0a1c2f682ca839307340e44f359db63cd479952b580820262715ce2b13c141be1d590af09160fc256ad06f15a94ace01a8e26a4e3132c8fbc10b1d6941be030906f204d45962ef8beea293156460d8241202e38042dc8ea98d1e1642326cff702163aa20d3c1a70c9907260e4802aa2071224209507784920a5414d837103ee214a75ac409220640ea569c45b0cc63f64249840720ed06762658eb51fd106663c880a100ba10c2003c19d000e066255acad3199e079c55a4ad383c2078c5694f6f88ae04cc777475d8986128622b813307b21284777875d001a3dba636c4fb18d9379e1bd8379077128e62f68de686db0db423d44ed89da0632511ca2305aa28e2539c5f70be611b22bcc6f31c3615e24cdc5e51cc113ce1ec899a87bb00a40c685f70be613cc1ee44198bee10624d5c5390a6226aa4ebc53913ad274e4e98a7313aa14cc4ec4a738a8214ec53949d38a8614dc29e89d2994331bc63b84fd194131be27c84fb18dd15fe32b857f22c941de07d87789bf315647964db18b7216d40eb852c9b371b4c93849ef8762366a4f3c02f1da5278e2b091f685e70bcc4f182fb05ea28724f1c2f313de0be44f142f385de0bcc17589e694ab090c5894a158c5a1924327ca550589193615891488b6719342f4864e86af16cc6e8435585620a72146c357051a0d521a9c2a10dfe0d4a172c2f705ca285265acdf91969286616b82f105d228626d4c0311b512abe0f381e1155d343e83b8d0e99ef081c67b41e983d236c2915c16b2455429610c90a48a4b140c2924efb806e3bea60cc5e118314ac600b8fa09e330de478c473780621cda957c6d30e7e433a956c61908294aae1ec804f230713048c141878b82061a687cdf71a1d3f5e01b8fd6a553375c8b5513d9c5644f23acc0390ba213f43ac52a383ce4a8a292c18b0a4a13d2953c5e10cc647f47a552a5805e2ae27fdce7918363fea951c5d121214a862fb851090cb147c432529f8bee17bc20a4e838b563742621c20f188521ee43f88830ad621ea2d2ce830b7e147c2a883db0b4937262e68dc8a46748cc0de4b8d971a2fda66ec1d70539331e6638cdc99df081c1078ceea53b47cc123529b94162bfa94cd12717f5283601b8a0d01252cd694b8bfb09f62cd294bc4f909fa2cfa1aec4f706b93c9e8478061074e0fcc3c880a301823c9c81a522f8b5e075c7b45211a31e0eb402d8fcb2421460e91783e29ddf3ccc7779182a523046c6ed4f4b8cc63d2a947c4f714113b2e1208ecaa51313ac288507b845641ea274c05b074e13a403f5275802e01946e78394a4d704642d652699be205240ae805f24320292930c5510b86135a928c14909653ace26c8eb29f5b118c23283cf0cfe174c83485930b6a19747d65117a33e3aae75591f69d93132c2e791170e7e1bcc70d8ec8a46308ac910c66520d141be83783f2a423463c76c9156a2231e441f884a7211d3e462ea83f49d8f041473d4d3987ae41424c0c02f01251c0e08c911089e3074c278852c8af33b1c2bc46e38c1e3e42088c27d02221b8c381497392e6082c1038cd692e734e41088cc885bf25cc16f898112f60b5c4be498185d20b744c04cf7842233da05bc0b5016e028227ac55b09e9480e14d92749dcb02ec0728ee49f9b013c1e98fcd22790efe22d83bea3ef0de480c51f381460d1405051ef8cc641a28eac105011902f620080bd015d214e43388590496214a8e3c5591a39402e805918aa37b172c01a82151b2a0f0c55c51ad80c20e9a8cdc1df10b5465e08f90c89b9b077c6e651938ab240628c2c1051eb545de0fc807aa2d7003c001515382263a2a44ec1e104b12226449888905aa227203ac665045901ce03a80730055415601b8f5b011e03ec82a514d8192209a726c5d11c99440e1e086c8a1ef00ec8c350eb8192205a455c5d103ce43aa443c88711220b8445550ed805e172c55c50dd843e04aa868c43b07c538561e98e14a02f09042ac90169c4b389473d415d88ce0572862c2a105aa1bfc38e4985930a0b844c050c38456025a79ccf390cd21662806c06106f6403283fc1e300dd4176030837b077a403684790f924210046005801120b93b7e27b8edf091d1ba6374806ea00701840f481ef20051b7608686dca0073dfc0504fe79fce3c445e44fe79fce28c27f9cfe11e593f9e5e58061099a43443a287410ec238743a580c900de3f9c2e0920f030d3fbe21680c10f2137066e080ae9fcf146c29d916b07513f862168f9f8bea3fba7bdc12910293da6277852a95431b5c3848aa102bd37062fa85628edb00bc918455388a6370400085530ed93d2607e8c528b47168c3994f1197963c3e0079011151538e693d8e390e8a405275fc2b324c1) (q (ReplayFast.packedGroup 6 0xbb44c141b78bbe39fa0d7c50b059a00f41de86910cee16242c7858315fa19940db81af008242541fa84e1015604bc2f486331bdd1a4628582cd007a0ee233bc6a70b120fd433b46338c66441a33bc2cd007a142c1de42cd8b1206bc166869f0d2102ae7f280ab0212043458245e985be4b0a1f7d2c71c0216d2166cafd036e142c2c78589082619dc3508665059a0fbc5f485e924ee2fd22f4c9f1143e0ba451942cd8b1219dc33282cd0d42142c57e8413036e00f4020802d0b1e13dc4d783870e521dfc60187410bd22fac54b8b0513e613042668e7b202a30345d387811d8630422f4c40913e2287c5208a3f148a28cc2e884bd06520ba42f449af97ee2f9426389f28cef142c57e8413035e1624529851b07de4b444d7928908262fdc33b84c7148e150c5245289807a2bf401684f7070e1c7c3bf872b0e82102454b9015231627846088c01181a4a247b2846521ad4b4620992d317e926be96889aea5a719dc93b92d19482150c521469190b61a4445a4afd8a06184c5758583003a0f42348c543116d0b3631781b70082007428585830b1e13dc86b83d108d219943318691025a0b3416f8be50f023d6c57e52c384f22dec5ea5289802e0e941ff8f64937337e41ca4677937226bc21f89b08bd30a841a8871b0e2e1c043cb827d0bd219da8fac2bd2511089611291909fcb47d457a4df58c6a19c25b2cdf5088211144fe40ab81563f949618b64815747d4591405780ae02aa928c46724a11bfe1c5861909020fec208433b86760ce405246c18dfe0a322d9c5b30d8209ea967c25306a12ff62c78bfca0eb12346f24073857a41d403980d4834f0c4c0d352cd86062b52136c2b704da0dc2965c45b09251b6e36d80909ed73dac05341118c0a0be408852c987da0eca963c5b503ae16e2962c50b0b254b0e0868afca58300d4108808ea57f13c4296837f00554af66b484fb19c14a3e1038b468e1b3a840e5917c865b1c341968b508dbf1b7c687820d16851c36196870ca39f081c8e7528983961552100c2270401450626f9140a07f40fc7aa52638d121ad27e5d157081a103c8c7805b075a117c7e585f8a49b173c1078ab89d670d9c75945a58b4a3d4291fc52f1bfe076405145a38a3e168c8eb521b881a3e6e5758f9a9c27384c3ba51bf840e2ae28d3c73f040641aa8a4caeb081a15847964fab863627b45ea4df99f5637e21dfc45b09a20efc247510788d2435a157c2af056e06fa87ec203157143a6019919ca1bb194432e8e8c8ae70f1c2b94fc180663f0285ac119043e46427a0c297052207fa51ac0370cde44bc2c882031e81288625490b493e727cc51082e91469419e168831c9f8b119c0794479897a113c23c4c21875630827a9d10504ed33be2a88cee89d300fc2744f4984122f5210ac215163d3c9e28c8a089e43147c4674ef788c60f4275fc84704a220ea569c4d115a53a9e2ec8c66874f47cc0a7406580ca149c1d34e9d8c2a3a4e1fd84149c8f13dc7854e21898e389a704d07501a536561b286b2890f122c243848d1d4d363692690e89abb106c86e8dda8ddf15442df86ee99e3103c74e4cef8b7e36522ddc14f069216ec2dc84ef0a59336e2f18daf0482409c8a4478388de37ec3c14cb5877a423a621c5d31d250f9e2e583e71b85152e037843d0a9530868888f2696f720cc423825310752bbe0b78e1895b748fc4874555868a1552308c6111e412b560738e208513184415a82888187030c8334aa9a0ea0372540cf590a163c0c7f6848d22c12996203928e94c7106c90d8dda94b704948644a2d86de3aca515ca5b087a2992470c1371b89061e28d8186918f113c777475b91c21d6c46349c98a6e1f0a4d2c51f084227224ccc061237d265e12380a4932b13ec431499387561bd24c7c3d51571262608f8dda91d30eac56a489b911e0b5444d48c38716104a44cc57d2511213e57791a718411e665a68cff040e32fa3cac10b15650b9e1738b6a8f1f193c57f47119bf63822186c03d06191c3665a820916611a6601d80968c9f2fdc0858ba0842b322410a8c688c5b000c6a2447599de2dec1048b3a88e70f2c015432f88c21174057432d988632d2186c1eb14e90b9e7a48c9c858b2a040f18b32839b00dc8e44175865e285206ec0dd05660d9c06940dd8566357406e910703d6035206ec30d05663d4c06e8175039a22641598fc51aba0a5c1b8817b039a10fc44a417581ba0acc7e28d5d052e0dc40bd898902de05d423a860305ce18b44c7878f0e1a0a1c30d82c5065a10fc4ca854113310cb67e282b31aba0a5c1b8816f109d0b16196879882eb0acc7e28d5d052e0dc40bd88d511d2037677b88c305663f146ae829706e205d40bd8ef7092e22ec4c482b31f8a357414b837102de073477b84730c9e265c516832d01ba0b9c31682c50e221e5414385fb131d193e4c4847305663f146ae829706e205bc0bd81cd1dee17f432785410a86264c1738bd503c2079c66d8adb19e200f414385f10c36363453186991d7d264e77b82b324c628aa4c7c2e71551193e4c989a5065a0374173862d0c9e2aa24c4d0fd1f8a3574159829706e205d40bd8ef71c8e210a4b6c96d131e26324b6c98912d614cc4b649898a7615044c4503180aa029a723ce47107d1b7e5ea86df17dd391e21f88489abb0acc1ad80d298a7314c5f7810d020e) (ReplayFast.packedGroup 6 0x1ec33b41f184de1eb43e18191003a026c04c831704961e7430581f08497064400e809b01320c5c12582d5060a2fa20f8c26f0f5a06441bf837d17aa17e416a86350f55070613787ad032200740d8809b01320c5c12490011f2e1fa489b868b0c161a743d487c91bea19c41fa87c306521eac31381c0836309bc0c8837f06fa06c412487ad0fd2182c34e868b07ea1f0c3e483290bf2437472786270c6a1eac0e087a9056a0a140f88279057609ec3df41f183e219da15dc1910fd21a743e1853f0f45070616a871d17d22fbc38b85c10ce906c613787ad06a20fd40d8819103820c5c15d8bd517d21f0c182c5cf21ba2fba15dc191036207041a882bb21ba064418b87ab0f8618d46fa8bfd0c161efc29e87c4849706443d587c3060a092c3d342bb832243741a887c30322070416a87a9034e09ec84687a283830d440c8837f06fa0cdc72790dd0382185c6fa82ba83830d4419b837d03220dfc7278bd521ba00a400e87df06f2182c57e8df503820dec3f04379866e0df4137819106fe393c5ea90dd0052007435c862f0c2607041bc837b0fca14f43f1437b85d2143c3f6856d0fd50de63f782e90fcd0d460c8869d0fd10cde3d282510f850aee5ea87a505ae1eaa0d8c191066e0aec30a860b03610aee1378337030a06443cf837f06fa393c15d4337832200a400e8023004e1ef489684110f6e10cc3da426f832200740148023004e09ba15dc5f90796009c31a865301ee12c2151c37f06f60d44294426f8d4e1a842b84197a3da2d4a0c8c197003a008c151807b032244b41bc82bb0d5209bc1e683370fae14d440143cd832e007401182a300f60aec89587b485770aec3e243798322065c00e8023054601fc3e0837f06f20dec29485d907650aee15d8197054600a4013801d00461ef403d912d08721eda15dc197003a008c151807f03220de41bd92c88547379c3d84191854644e40c8427b8366145a0c8c7c304f606443e242a38f861f1413dc1970a861e8a0c9c0371e7d06460cb8191032609be306801d00461f420c9c6771bce0fca0c8c191032e00a400e81bf079a16440c9826f0546334a137c197093906460cb8029003a06fc1e6859103220b4c0c987f905761a5c356826f04660264915827b093b1e8c3d481950f7d09ee1e6859104f60a8e3e587c684f70f2c2598023005200740138cf30f921ef424e87a084df065c014801d037e0f342c88193013609bc2b74191832e064c1e6827b0b2a46e457e87f704de0fd40c88cd30d5a1fe213dc7c7079a1fd43fb89f30b220fd40cb819306fe0df41bd86950d5a1fe45ea827b054617e42fd83510a5220342b587d9143e1f6a2b5c56b13561fc22b5c629054e0ca496787170e321e5c3b490250c92167c2b5880686a30f3400e8023004e0dec96392bf0b690a8e0c983cd079600743e6864084f71f743f688130fe60a8c302862906520d4438d87190e021da413d8649032a15945c688088ff31e8c3e182530f591fde0cb8a448feb065c014801d037e18340118a4507e6379c3e8c9cd00f5145e1bf83790a2d1f3e1918a148f9b0c0c04c82308adf1e94287cbef198e418c5ae41978ade0dfc1bd81970a1e1f0c3e2853713e1065e2b781970f861efc29887c08f971efc2b587c28adf0dec1be87fd0ade0fb426d84d508561aa43e283790fee10d420987f48bd30a5414d81fe8adf15bc3e5880b228106c62f481b10886110440241b18f9e06c43e847cb900237843fc87cd14a61f2a3fcc7f914a610ec3fd47f98ffe11043fc4801a3422cd43ff8445100146863e787d108721f328a0c3cb06fa0dec2159133885e0304259456f8ffa15bc1f8510780ce0ee259ac43d08762012529c43708661f3a405c6930fd300a400e8023004e15c63ce87bc8adf01e46f3450f879a0dfc1bc89f30c1a06ac2ca850e84df09bc3f48a530fc909be2b8856f0ada202a0c9c19304de0de41bd8b350ed619da59ac37b06fe064c38287c104de1f0c0f885370a621f144f987be84df0de400e85e10bca09bc33b87a5013607c440880d90f7e347c59a419386f20074011837b0f46441c3e285430f8617940c9510786f20074011837b03261e8c1bc801d00460dec2f287c307e60ee403d89cd0c1a423629f87be9fcb0a9c19182db259d27ce1bf837913e52bf63068afc836310fc0d8470d801e1c327cac12322813bde304827c9d870df477b4a2d8bb628b273bc22122652bbe0078a8e81af0ae406b42e585e20b92526d0b51ced288601b8386901f0ae457740b3816629320f4c05f03d11f561ff8a208fa70dd491e419786fe0dec382419183221f643ea81970fa52036409880f0a6220326f7c133187d30361818d7c882318541bc837d0821145e30d8516971b0dfc1bc860d0a2d2bf61bf83790a1d055e19c815694a715ac3f14811a3422fea2b8c8090ae22042524cb8d15fd29161bc801d00460dec0c9d1eb23fd06468d7819103261faa50fc5310a6a1f72317c62f1d191ff61bc837b0ff927ce306851493e31c143e0479d86fa0dec3e2844508721e7484687b6935f173c36d49858b922ae24c1c1090db51f7e16b82d50fbd1ff61d987b08d230774062807a8cef0de48ff4633823e02622f4c7fb0ffa06c61be837b088a10e43e5908d0ff1068e0d181b1005516267ca84488b0700fc2318e55255a0e4a166c98505aa))) (q (q (ReplayFast.packedGroup 6 0x140fa8d5d03ea00141128bd10836080c800804321c62f145d786470c5d11f65d78fe3151508960028223083607d60fa8bc6823f047c112415389962e6a070c11f218500165e180050ffe07d45c38bc720be1cfc1ba83d301c22e6c26585d10d21038637984510f62153c23e8bd1244e2b245e9400597862e1c82f873f0de61ffc0fa83d306ea11443d8854f178e11f43f68b9b0996040423d905f0e8238743a28e430e7e1b842e88a8b17a222ac0f38569000a01bc12f815301c11fb682f873f0de611441ba83d30f62153c23e845120be1cfc3798bd113121fb45e2447d9eb23c0c28580fb080e11f48b0480183c22a223ffcbc30ffe417c3a28e430ba200ec04d82030b6a09640f08bae8fff2f0c545905f0e8238746d48bae8f8326248b941f58f8207d43ff83d3001e2a5c6eb9257181d1ffe0fa87c107be2f747e692a9152d07d61ef87c1255207d45cd83d31fd2477c39f86f31d822a1a3e0c3d30ffe1f045dd803914e2390460887bd181d1f063ff83d30f811fce01d87f28f831f045ee47ff83ea2e6c1e983df1fd21cfc8ef872107ee2a2401d916b0fe7461c19541f583ea40040fa8dd707be000a0facbcd249607d231ac3b710b517fe20488ac83eb17fc7a78bcd0c6a07d45de47c1a27a2eea2ffc5ff152d1c1e1e991828dfb09241ef87f28bff0f4c3e044238ba2078421190c71a15153668585d1197e2b1c88c804f1d5a36d2211ce430e8a417a13ec4cb04f9001e27d800684fb172c2b940078ba20f4c0f090c70a8e001c2a6825f04b214842ff82a504fa0c9437e870700a2108c1ce43299166216c0f383288663132c1a690db04ba0cc411d47fd8ba21d1472181e12232341a3fdc3df073207ec1db87fd173617443fd8cd715620d340f389a9136e1abc4d847fd99923d7c56747fb8ba23d7c0f0911915b11fe669887f7997e3f8c56347e987a62e6c3f48fe923be2a6a3f4c7e9252a3f342e58d528fd30e043f48ae8870713e41c147f18b9e1fc20fad16d0e7a1cac1e981f48feb000c5674567898e10242b347f380062b023f8c3d31b191fbe8d5916c8fdb191c73a47eb88ca0f420b3d001224a01045cd8dd71f422f443f5915d178a2f0c0b380ff170d059e1a681668fd72fc45cb80ff17e22f8c1a6901d02cf1d1c37584cd02ce032454547038e062f123f4cd1719fe493c56346dd80062fea2b9c57314ca1b723f3cdd717a107d60fa903a8fcb003c54e47c580062f1a2b9c6470ae61f123f1c70317c91a4674590e50e8a1d1c07d82031c861bac34847c98f922b823f0c5591e151f7e9588e788a47131482d8e9f0a451f7601d87db9f46015475082471ce60a4c0e8879f00f51f66000839d08422ef23ebc29303a91f460078b42894704c425147cd801e3a2c90590e48d2300ec02a8ea11cc608dc09882590d22057a3e5c34d22321a440b347c9801e35123e3c56307a11f163238e648f873c4457847c1a43e2a223dfcfb71acd1ef611180be8f6f0f7c7888c108f6b141c74947b181123f4a3d6c5d11fa9192e10c864a8caf0874781850b081a3fb42cb865706fd1eae1e98e208f53130471341a3909609c441b401d803a068a02bc01d00ad1e9e00e8f168f4b00747cd4073803a01ca241c01d09051e8e00e8ee083ab00740ea47a1803a2aa2061c01d01851e7e00e8e08839300740e4479d803a36ca3cdc01d1ec11e5e00e91928ed3007479845b1803a16c2318c01d0c611c7600e90188e3300748174717803a3dda351c01d1b591a8600e8daa8b4f00742d34697803a29e21e8c01d07a106a600e81a880570074015468b825e211a33ec20f18f519de22e845f21ae470a33ac66f0ca70f4c32982031fae253c71490550b7a101c25c8da68ca741ac39f8787200a16f425c8ac4870710241c14649845a164a320d0df130d18d61e9921e8c5f172c8a784fb1cbd189e20490388c2f101c23c4613803a36cc22e845f1f163efa2fdc01d21c23e9402a803b1cc6306c6eb9193029e0a5405b91768b6f00747318db301d23a2a167c63f059d16d611b8ea08ae3102426386c88adf100c86b4487803a374c1ca83930a0a121c678921a8ad7108459545418776445a28bcf7f1ed5143e10191ee8963434481e449d8a161662208cb850e062e7a1e6cfc318fd0f2e50484072322165c07d8e228747043c625437f837a06ec0c5861d0bf1073e0e78e0086d712e42f086630a02141c575848f081a3e2c1b58fed0b2a080c24980fb099a02442608ba90da61cfc1b786b70cf6405469b436b99860dac33e86250d610df63318ac5040649cc82a83cf1c8d0dee30c8e6885f3138c46842f597ba10245eb41d985f20bd444141d3803a074c0ec802a86f3236c2a088e286a30dd42278dc6866f053c7b5432983c2248427c8ab0860b0c1407e8e16860b38b45c2418780c2409c11b818707510aee1d583a524ea0e8a151c5cb1c750a165028a030a6a267213dc3670d7509be2e684b6849700bc70f898083e3083466b41c184263d220d8c03915ed06460e585b680530a5475840278232430a011cfa70f36482200ec027004600740c886a31391009e00e81910d3e1f12011c01d03221a3c35182a30f8100760c8801d0ca6197c746401d832200740d880290046009c3de81c103e21a743ce41f18052009c00e80230f7a026c04c819107ea07c43d49023034e) (ReplayFast.packedGroup 6 0x7c630e841482cf3d3c5cd413987a61ea2089c3d301ff00bc92640e78ab2310a003c3d3041e26ba002c00501ce001c0208112800f039c1ef81671d16148c0f880071eae1f0a003c1f1000e059c09c80ff173600141e9901123be42049588df11829001e0b38523000e039c1ef81f11e2202741118d6e83e3001407387df01fd059e002811b01fd04e60738005000e03fc72e80192096118409c41138436448c07f40e7800a03fc8708113000a03fc08d816703e23d6405480e682cf07d4089800501fe046c0b38f5917c62a345078bb082cf00146ee81f5022600145f08a8d02ce15a20fac0ff000a438400280ff08c21e740f8c0070226001407f811b07be1fd431692b50ad105c61dd84868227001407f90e1000a03fc08d92b5000e044c00280ff023611840b880a90cc6124c24a8fc90972101c86787450e7a1d04721872b1c3a07c43fd8027005a0bf45718acd15bd07c62e883d31d321f6481c4171800e0f7c1cc83288227001407f811b02263d6400384a08227001407f90e1000e001407f846107be0e643ce832881cf07d45cd4007800a4a4407f4005979a001c020867903e2001c1ef92a9000a039c0b88006800b039c00381131736453c002873f0e420e0c1e98cf91d921f8a089c00703e2039c0028bc702261a641018ad707a62f143238bc30b9e0f9439f86f31c361c842bb83c70acd07c60039001044a07c407380071bae1fa468d4225800e00140898f5903e2039c5fd924b153507c60738bc3178e1fc454541c1815a03e2073c0e70fce001a073c00701ce07c48a7873f0de62e6c70d827d038107c68a980fe81cf039c8a7873f0de62e6c70d827d000e0706381800481cf001c08f800502264644101914f0e7a1cac39f8e1b0b962f1432385771516153c3509159179d031e0e081f0800f039c00780e7018e001c1ef8399044a0edc17c87bd0f6d0be606c88b309fa4af2112c0431f2e1fe2073c0e7000e031c5ee8e9917ed039e07f800701ce3e643e685b7044a35545668d50844b439410180ff1d1604640548b9b018e001c21140e7808603fc00380a917361fdc6078bdd004e0892063cbbb000f0f4c063800701ce0be45cd8fe90e7e1d043908e1d07ee3d7c13340e7800e031c07f83d301522e6c7f4800f01cd001e06380ff07a60cc41e5915317363fa439f872107ee001c67c873f0e420fdc01d8bfb004e1ff2003c3d31fd21cfc39083f7000e33e21e5c33101fe0f4c0548b9b1fd21cfc3a087211c3a0fdc7af8a90866318bc5d840e78b6a2a22063c47d018e039c00783d301fe1b845cd8fe90e8238747af80431f2e2b2a073c0c708fa010c07f83d30662454c5cd8fe90e7e1d143a386f31c861bac3e680271f3243947458203178603ec02a84cb01b60f7c2e881e10f96097c12c8bed046e11e436184e32062180c3e780e711290cc6063847d01fe0f4c17c8b9b1fd21d143a08e431c3a3d7c54d8a8d0086009c2e881e122322a3a17cc0a901fd031e23e8043018e3e5c5df40c787a603fc23e80a917363fa439f86f30996010c1ef80c706623e648728e8b01f60be41e585d10b8a33521e5c39909c623442c58397080e4a7c77a85291e4233d217cc3df19a6179c2e882f88663439474585b72415031e0638aab20222f02063ca890b360f4c07f80a917363fa43a386eb0e82387439e872b0e8a390c39f86f3099640f48c58bbf17621a4437e85210f3a15642e8842500de11a423580c71f160cc41e5822b176511f607f914f0b961cfc3798e1b0dc22e6c265857308fa3f8c00386ed216a2bba376cfe30aca1f3455e447d8aca03fc3e6847d15551b860898dda8d232f045df879b1779148e8a7873f0e42148c1fb8bae8b6b477c5da454d9bb62ed2291cddb178d03fe291854d01fe400423ec06708f915a67f18bb08a9b28c407f45419cde3462291cbd101fe0f7c3de8f1117a503fe07f8bc283eb2f5c5d8803914e213f45f191990f2e2f7a07fcb870ad20f4c07f85cf07ca1d14721873f1c3615345cd81f5000e16d429184cd0d21148e892839917360f4c5e283df1f7e13dc9218523041a079c54c927b0a822a722dac47d0b6a1b845d9400787a6173c1f2873d0e561d1435f8e430e7e1bb410480068b6b11f42e785b504b51bf60f388008ad315a407f46dd83ce490a2b4c565049212861ef87c48653036412483b703f60ca207fc0ff0a9a4a8c5cd40ff81fe15a425080ff0a9a2e6c0fa85d10dba2a9c61881e11cd61d14721911917de1b860928e8a8dbb15340218b9b049207d483d8a8700aa3a2c2fd87dd01f62e4c26286dd1869128625080ff0ad3375c5ca44a181fe0f4c2b484a118ae44f461844a1807615345cd824903ea0f4c83d80551d1617ec07d86e10dba13143ee84a08dbb174486787450e8e390c37586dc8dc3312489e8c288dbb1f2c61244a198aa44f461740ff8a9a2e6c0fa84a1224a375c5f7834d01fe174454d84cd1cd61d1c37581630262398a250c6dd049207d4531854d03ea2e6c1248a8b1d1617ec07d87dd179e133425046dd8c5e09241ef8dd70db918be5d78e99178d15360fa8ddd0a9a18bc9278bc68c5f15342b281f519321bf22b4caa5227a2a7a2a6c1f51bba07d464c854d15363f3468d454d849207d464c81211eb207ec1ef8399076e0f4c7248a91227a2a22112c249156a15320facbcd000b)) (q (ReplayFast.packedGroup 6 0x1b0e0038b488d630eb47718e9100ca368234cc21d017d064e2b491ef09ee080c0c946918bea02ba33cc4fd032507e62e986651d6507260e481f88ceb11843ce46498cf61ac22fdcc990bf516de27b8568848717a471b40e18b6e1fcc01d80e104861e72317c5590ba6164a315c773130118061038cbc8b6b46d42da405985360a4c02c80af0e31175e23683dd080600aa2daca7308da17c428a457b8226078453f457794e60f42272c46909662824854859089673e341e844b183c6334a23ecaaf17a9116626480c9126d107e283858f05160b121e9ca091d3a16421e3c96f12d614f44b8432990ce218c29e8868858b21ac42a82e110ad090e02a8ea11cc600ec745824301d204ac7a7813d04e70f74015819d880602ba0b8c413253620fa09cc67f09aa12ca089c1e70589023e94f8a08800f2f2c002c005033a40445e94005883e001c04785cb000a0ca40ce802f07a6402c55c851b04060f1a047c32902720672003c459011e0014139800707be399c02283df073205c4607408f8652067423e808f020a03ec0898087170e2f4c2d685510fde2f3a23ec11308b30e641398007000a0f7c6bf819d2022305a089c3d30652067422c8113011e04147fc8b9b178623845c34459883e06741e983291ff22e6c13980051df2023c0828dc5026e2e5220fc329033a00bc4558bc2878f07a47e7439fa38e44ba139cbc706520f4c80f819d07a609cc0ce929517a206741948721144213dc3699071040616f41e38ffd1c1a12e48f0900484e71b1c396873f096241ca0cec007151504e670a8b9a811f1c541944007801e2f0c00381390b9e1e1c1948139041e1cfc369808f00021c1c7a78bce800f2e6c00381390b9e39aa003c00706522e6c07e810b0272083c1e9873f0e7a1b4c395808f00021c1c1cf839d083e0674139855117a509ce70d820f0b9e021c1e983750e7215d42bb84e50c0218ac22c873a833b0ca409c820f0e7e1b4c0478001033a001c13987071c36173c07d8005007a11f41cb840d179e00146e989e288fb374c27b85050af6190c575849309a22f3a139cf830651001e5e18139000e0ca20cecbc707a604e41948037249a2f0a09ccbd1001e00141398f030a16067409c832907a617148078fed000243f47954273833a04e45e38bc3065219d401b83d3130a082c5e2419d979a0ca40ce8273173604148208b86878f2f345e383c7065109ce0858bcc833b04e4194900f202a00047ef4139801e09cc5e880050a1606742b48be307a60014194819d0a1615a423e85d7173616d47a78329182a174409c80012471175e5f185d105f22fc223ec4a31ba6142c100419d88fa2f8c002832907a6175c0ce9227173506765ea85591e06101c28581090c5e190c0ce8bdc8baf175c002447d86520f4c23e86790b6a1a445cd864920823132348c649021604246af467988fa00142858227061a45f2329d29d014518b60858c1088fb001419483d308fa489c31646498ba21b6a316cb9b0ab23c0c285803d0f3a0fec316462f8b22165c2de82030db518b68e884151dda185410185910b7a1b6a23ec005044e142c23e45d78ab2089c781803d1dda10541fd879c8b6b082c68845738416342a139c273178d0be6105898284e709cc5e882f9065109ce1398b9b17a6489c0024273978e0ca41398bcc8ad3174c3f04567887a22da291c4bd2509148622890588947103478144a18032420a212c55d0fd50f2e2ad924083a7074c95f4267a51e096411b84a3014d00160028328844b2aec7a78cf4800b2ebc1e980051ebe38743a09051073200148de83d303c63d7c36290e71c3a1d041f183df00ce0eec395903d217e146c1128e1517364aac20e8267202e404479e8e1517361c5407d8203254e34ca133c7f91ae634d2112c1fb13d226cc30689cd0876240a002c22507a600d40029009173646f426387ab07c6080c39f86d3011a47541e580fb001e2a1c09b92b70bc20dbc7f5904902f908961e98035000a40245cd8479098e0f8c39f86d323aa2af48208c32800b0014211800507a611e467f4005800a08941338425006a12841e98e270bae0dac3f044259e1e1f921dfcfaf1ae638447ec426787a611e45e14225844a46f41e5422587a611e48de8d02800b00d421282670b7a00141df822507ee1ca4601808f0943080c05f4225844a003c56e4225806a12845cd850f044912862ac91e917ca4b04369873f13c2003c56f866314590efe2e283d31a3a0fdc3bf874107c612e469985bd07a60df2002c2670b8a10941e98479006a0e6425083bf07ee1ca460192c117aa19d400243bf877e350439f8f1d23dd12866aa82f91a8d099e25087870e7e1c841fb826689431e1c39f872107ee0f4c23c8cf8884b128468f8035237a0f4c23c8521084a023a290c6d50efe0fdc3e444a187a611e48de83df0c590efe6a08d4713c2198c1df8d42833b042c0ce447d8ba6429a002c3d308f211f400284a1157900161e98035000a2e6c804879889430f4c23c904119f233fc61984fd230911f61e98479006a023c71386d50efe0fdc5678d41099612f45cd8f4f1a8511e601a85d1237d109600288108847003c56343cb801e2b2a1e3c03724910e0e26f925e8663137c8f78185024608b2194c00515f10be6331865284fb1564324422587a61dc210dc6510d6507d6265810b2381) (ReplayFast.packedGroup 6 0x450c1654267807201841338f6504fa0cc402185d70c7218c41ae80611eca115460d829504e50d7627185590ba61a1c75243319eca004c1de908f0faa1e4213ec03900260cc42e9827c866302a463084e3077a22c217cc3bd074909f62ac84e51ec906564458861032a2332138c1e31f81099e3de803882cf3c547b2403980722f2a089c2d505b62154138886a817f0ef442d4039800e02fc5db80bf15ee02fc0098a89017e00e487f8113005e174c3ce845d08be1e5c2cd82671f16059c101839f12e5099e2ac833082cf332467185d1131d044e01c90ff0ba6156451a827d09ee28843948c030a1e41c205fc0130226001c5618113017e00e4089801321fe1e5c0b38a988227044c00382f91601044e01c879d08be1174182801305f2099c87f811303f62d542e885d3077a26da133c2f90072004c87f811304cd0be601c850f03c60be2198c5910cde09f217cc5b705f10c167c5856885f3364c78f426789fa143c7e040e7829e030465a4039975e00e487f8af901ce00e481382371c9a33fa0fcc1e10ba2066e2e98866832744247fa416787aa11e455e40e7898e2be401c90ff0f0e2f0a070c0c9163d02fe0098a7a807300e40038c008073004c36180bf0072473c3db403981c21b0c00980bf0072001c0f180e709962e6c0b382071c9a11e478f82370782012478d8aa3014e316c09881050789059e2ac8d3d1a963cb40fc822d1f59039e3c387b681c31b0c00980bf000e12f41ea86da8073001c01c8ad0817f039c0f180bf0406038478f40e7800e2a4a070c0491cf100e67aa86d30e7e45b457280e7046e3932009c00f01c200e417c819b0cea0c1400981670fd2064a0b3c30504ce004c7aa86d50efe00dc3e1819a80270c140cd81671eca3f2c3cb867505f200e40078c511aca34fc66f80fd026600d410381e101261b6436886f11b2e3db40098ed70ad1066e1828267033600e41c48bb884cf00e4133430580722c0a0cdc03917720c140cd8207006a0be41ae815102ce00e438880930dae36f41af83e906622fd21afc35f18110fa60b380390eae35921afd1e7080e455c5fa419b8336059a1aec167007215643f3430582ce00e43ab8b6885f300e417c8c83060a059a17cc1670072003c17c8c71199a2ce467490411e9e411c6158ceb0c02337c082803706bd0be601c826705f22d2c641904106b90d7e8e5809286bb34a41038679020a30e217cc03902ce411c5fa4267801e33f20b3c00717fe00e600780e10072001c2ac816704ce17441af83e90cea1e5c1828af717360be43ec8c2e85f300dc1ea84c523820be41ae89d687d300e4133800702ce0d7c2e883f715ee0fa45cd878b185a1a8484943e9801e3d3c1f480370f350fde2e8800f20822bdc5cd878b0f32133437c43e999da0f543b943058cea0c121afd0471971099e0038039176d059e0078ccb1666059c61387571992099c3cb8cd1060a31ac07e905721010c1600780552056398c7a6835f0145099e0078cc9006e309c3ac8cce82cf003c2ac90410cea1f146358ccf0f9e332201cc00f007203862fd80e08073099c01c816707ee00d40078f45006a13f40a88f5b23320c1407e87971889059e0b383f7007200d47a283e8874f0e9c05043e987ee00e41f48267001e1f8402a800f2056398c7a680a306be148c3c687b486bf3d9422f87d505a20d7a3dac00f17b91e3601a875988a204142b84523801e2e221fbc03907d20fdc29147578ab23cb47e587b48a47066c1f443f7a41e39320cdc00f208e2f5a01cc267001e00e40cd85230f2e0fdc8868b5887ef132c1fb87251b7a1d647608b108a47066c01c83f70f1a1dfc3a0852283370fa40cd87571eca3f2c57f47578f6a2daa0cdc46f0f6a2d1a01cc3e9001e066c7a7879716422ca42e88331164a00e48e44331807e1f7a0cdc3e9001e066c01c875706622c843f28b2a8663003c7318f4d183604f406783310f1b0fdc2e8926686632d641ad83308eaf1f441fb85d10efe49b45a7435f9eca11742ac906507521da43ab90350b22406c30d822d06be4a32350c6d30e7e45d21f4c055000e028c11b86c31c9a003c5ec4267801e19d43f5826700722be41f487991e85148e007878c87d3132c01c91f684cf156435087eb00aa003c2ac85230f8a19d43e685d104ce3d54369873f07d23462133c6750f9a07842e8855916d62db426583d5089e434c3a2873d1c861d242e982668f9b350c6a087cd16a9148e00386750fda17442918f550da61cfc1f48e3b1ae9148e3f685d10cea15645b38b7316e200fc79684b321a60e5c39f84070de6148c3218a5e8fdb19d40078d4916ae485426586db8db64aca3f5d04117351fa661580fd16711f9e3e28bf48fcb13f42e883d523391f8e2db919c8fc338ac64847df875a26e21aec037146a16f455c919d04060d723ecc0fd03251f3e01b92708f9b00d41ea90088f973e241d447b58ab2455c8c787b51e591f267788ef28f8b12cc8c747c39e5e15a23dbc00717b11eb665d8d09040a33ea381ccbb0e062d222ebc5d708da0ffc9294389806e3d5436a877f09fa49dc1c447ab9762082c5d947a987ee2bda3cdc5d123911e1e9578f548ee71e643d647718faa0ea239dc20516851c5667b8ccb04163362383c00717911c0e1088d088ddb463c8ab83ad00b60e9428086e18a320dea36dc20719f5))))) (q (q (q (ReplayFast.packedGroup 6 0xa60098029044e488202bc5e9085900a60098dd70ba602e40098509005200f4066805b04ce15640398e0702ae03cc02b817b007a14240668d990222436202bc01300b600f4285807b034220a402b812d0f02104c061908a80e702e40098509005200f4066826700e605ba066c9cd00b637ac03d407380261424292833102e60334009803d00b604d40d08079074a01cc20080f5015d04d60b980130a12016c92d82870a4a15640b390d9026a36641af878107122dec16f8bd482cf142429285590b1e059c1fb41738026016c01e85090a4a156403d81a1066200f40be83450f4620a20b7c013005200f405c850b04ce02ac097816f02e607cc0d0879e82e7104c5bd824282df04bc055805b002600f403d807d11861a5c07a80bd211503d60d085090a4a156478a80f4822306942c7864900b600f4015856f1ec903ce01e83711d0e4732014c5d300510376453889705b62392014c029002602e42848525066100a62ac801301721424285826700520374703817701e606bc3d386310372435c01083ff05f103ce00980290172142406e8e070ab2099c0bb81350a4a03cc08881d9111e0bec4364111906e20d417b884a81e7381c5f48bd501e602ac3c0815101b60c2c2e8813b02e62234472886717da23440f284bd022104d600c921681e720d4423824f1065037600980b90a1603743d3863121ae0ffc65a40dd817204d400981ad04ce00a4079816f015603743c0413584ce004c01480b90a12142c29281b5026a1e9c0b382ce826b04d45f48bd50ba248b20dac01304ce00a405c85090a4a0b7c5ea81670f023afc41a4191832206d417782e3112106d643782d910e1064641c883505ae20ea079cbe917aa174407941779e820adc0c8413585e605dc41d82e9106d03ce453887f049a219a06ec5590a12149478a813718c61e9c09a80f31afa037400c8025036a184470386b2836b06e415f82b70d6500a62ac8013017214241338525035606940d981b50b1e059c1c487811eca0fa40148061005500a620180af052a115401440f583e600f402b882901ba0d1407a426b85d222320e0c8191102110c43a417790e249fc441416f9076212c178883481bb09cc31d82c7258e0a7205cc013078a05bc02d80dd057a07ac03c83a50172452c1ad816f078a174c06e82bd00f2016c1d2914b017243cc2ac83c70cba19444e6830504e638d421683ff1b220d1452b85d3002614941358781107903760b78013007a3c241e285d304ce09c4066817706b6037491a417784ce174c1e2801302de3c24138841f025a05dc0b483d30cba19440e0441f8026174c1e28525078e197413589cd0f020b921fbc78107120fa65bd82cd17a909c6055812f04e22dec014917a84e3104c121c2f5107d05be1e285d304ce15640b782bd1e8206420b7c2670ba60f14121827102de1e42138c01304ce174c1e282430ab21494138812d02ee05a41e9865d04f90f4e2e98a5f0d761adc30886810cf612848db4271878e174c3288013078a099c121852521421e74135846d07f61e04781827086531a7c1944243815604bc422824307a6211a1e2c013078a489c2e983c700260f1401e805b00f619744ad80ab025e21141f48846878b0f141e343e98a7a21221e9c53f10650f1e2ac8a58838314942ac8f150bf209cc0e0426b8ab219743288f1504e609aa1e2c6310ab242540098525078a19741de8db91e050f163188559212a004c0308525074a0ffc786439f817a00aa1c4cd7d22860b22166c2cd12f625fc16d897c86f300dc705421b84363c3435942ed85da288c51742ed86f20bb41708a2686f3285c16d8a1a86bf0d1493c82c704e50ca619483790a8614fc46e435d910e226c16d82ed110906462f4819103fd0d161a483450b7106466c881908663059c096430b9e2a03ca182c67f09b21ae2172c3c705ca150c4c542e5932214fc4c642dd97ca10245f542c5858a27b41728a1d05ba28a2162c34b143227b213ecf15212909c61de883c84cf1a6400941f98d4e1a6c1f78a5e82273c9c58d8a088027004c5e5403988c20f42009c00703f22edc00980070072044c0fc826704e20f5413e913d0c26344a13ec1f90f6d09c608981f90f2e001c69141f983f2004c54481f900723d94089845d08be1e5c6608271060a32e2138c3d504ce2ec42e880330fc507e601c8113002609c413381fb04ce07e454642719eca044c22e845f060a00e4089801304ce07ec0f180be84cf088c8f7419b8c7e0b2a089c19b0026044c544419b84ce00e420d80390446004c0fd8113176217440f3819a84cf044c65f803902261ef45d88bb50ba200cc8e44113807248c4003826700262b0c01c82710086044c1338013077626e2089c2670026001c561827d0072099c009800706621e7468487bd19f6077c16781fb1bb6106c42b841f0226282442c83fb061611b431882c4866309f4003826700721ef43d6855901522e6c19881df06ba0d341c48d75098a0d7a1c4c0a917360d34265835f8ba239621aec00717cd0cc66a48bd51a9612cc0868617141109f6003826700262b0c003803904ce1ef4009803103f609f40ef863484fb352469e87c91a9509c61338039000e1ef43d6801303f60edc8cd8d3d09fa09c2133c0391eca099c2ac827d1bf2174c1e9427d8026099c7b283bd211e12a43c842739afa) (q (ReplayFast.packedGroup 6 0x43ec10c8b0f0a422d120b5c3df05ae05dc6e28fd121fe001c237816b169e172c0f68b4882d726246ed816d02d60e2460d85db1d9628ec35d41779cf2017481583a51b8a04dc0988fd121fe0f7c003828316ea2c640bb8b7e850737147e883df000e11bc20d89891bb62fbc56a8389182637140b5816d097a0bb41418eca871318c483a8de914110b5e73c805d1fa240ac87f838905ae0e968828eca85af001404583df000e349472d86d30e7e45b416b4389800a371409b8fd121fe0f7c0038d7b18ba366c763410f821e0f0471342f986d2428a0e6c223025602720bbc451097a25d20b7c63f07a103367cc87f281733b9401540658e0e033405c870700ca1bb41c4406581721c1c003921100ca3a441d6805b074a38d434b918e819b02e41d68e5522ae033405c9157081a103c7e58fc680cb0eb402d83a5085205bc0a18064827f00f4414807a81732f0c5e381cd07a600dc0018bcb000a0be409f8f4f000e1c2c0e68c9902ee16f41e480b915710f2633183c88797082c39143c9844e19dc7ca42f9839a0f2c17c8c9915fd0be61e582f9204e08dc1e48bf487970be41e581cc87a7326457c43cb80b63d3c00190270f22001c7ce8ab709be198c1d4842d0faa0fe424743898bce05da17cc389039a0be4333836720da048c26f8055000641048f981851e9634ec22f906685f30be41c4c2711a290be60e68c9915f2073464c822d09be3d3c00180070cc61c2c8ca82f90c022fa41d9864113ea49cc4f282cf05c227aa17cc005006e05dc2de8715157107361c48d17039a01540bb82f91bae496c7a685e6816702cc25042f9871207347a78bcb079635b417c8d1c87973d3c02a803b02ee306c7318ea1027a16ac6c083b3075238d4216802b0bee06321c4c1cd1796000c954800707122f321e4ce4d176907365e38bcd15f205dc2de81cd17950f16105911e873f1e146878b5082ff001469041779e9e05da09dc13b02fd0e0e1d290f9073d0b7e76f8396822b04540c0417781fe001c0bb8dd719322f2c1c182df179a2f0c1c4d09d05f22f4a1c1c0ff000e2f2c1128bc9159a2f3a17cc5c9178e0f845d7417782ee03fc5e5800703ca0b1a112c005180d06c641688c9087a10dc4718de1117d06be8778529253e0e5a0bec51f084229ba01ac0351d1d05de0bb8afb02ee2d1c0be817701fe001c0d78b0709be2c2c2e48a6905f21cfc1d98721027e1ea20d7c99f2536104c58585c914822c141d98627027e06c20becb0302ef2f2c07f817d035e2f5c13d84df0cc646540038d051a0200dc5ea84c10b8a478c17c873f07662e24369813f020605dc04941af82fa2f2c0d785d1070634620d7cbcb01fe001c03381af0e160f5c1ea813f1e8e08920d7c0ff02fa0e8c5e5417d979603fc00381af000e104c0be8d6d0ba209c445f8791027e410477d8a49108e47040b48441105905f601b83c507120f041eb8d830ae241040be43c587aa00dc00292252076081c600813f17750e8e26f837c835f06bc6ac8d4322f235421c4d03b1a5d0dc60d28a0886bf000479a40ff81fe2f0a0d7cbd7035e2f721adc5cf21210d5e1068d0684b72f941a6825b046e36240988788868b079c4db40ff800603fa032c03d1052019212fc5cd04bd008e2a8802286630f641e44271800a2fca09fc13f0f2103fe07f8bc684cf0014602411380c2414c55b925d1d9903fe5e8870702260b7c07f411397960b1c0898bcb03f61bf42e78866822703fc0898271179e2f2c2608b9b07aa416c3a28e43224a099c36e8a8a84e32f2c089827084cf4a8c55f411381fe377408940ff9796099c07f4305800a2d22133c267058f00145e442678b9e0b1a07fcbcb04ce03fc53d8af50b9e1d9a07fcbcb179e03fc545426797962f3c13383050b9e07ec2bd8866860b0f5407f84c10b9e40fc54440ff87aa03fa17dcf850331099e5e585cf179e0bec26f826709820c12185c1e70a950c163c28233140d0bee5e58bcf05f612e457c83d520b61cfc369820f25010bee5e58bcf15f20f542e783e50e7e1b4c1078e5b158e173c25e88d085f31304523427b89be048c1b3827b05ef41b48958184823f07ec4284113823e011405480611bb6106c813879123e643540b5813d022606940158e35015e0ea42fa835716190bce4d189a705aa26b2089cf2702262c342d8868885e3236c471853311bd043e0878dbf074509ee26f866704f50bbe2f892a085c7147c4ec42dfa2ae463c20d8e91019a06ac35842d98fa61cb47a842d7800a2dcc8de8ce6807f00fc02d83ad21563b8a163c3ad11690a8626b8bec84e73e747b542718b9e09ae2718c6111a1099e3338dd3008a0d9c7ca906d09be117c22e8aeb0d763b140c5824fa27237840df42438ce2379428683968423087424e41f1a17a47920f2d18f019a455a0ecc5070b2105f60be8b0a836b001c5e941af806e4712039cb6500e5068610e850b1e06103479c419b90fe09ac453417d982204145cb417b83360f420bbccf70f55031e12480c682e70f6c2d1416f88b6160a0b3c2110e75055e28183ca826b0a6483b41118aca1b7a07ac6050b6503ce15086c0819b0e2c27440c3898e3ad2009c1f10941001e0038013179102e66848cfb04162d22040c1e716ad00a66f9848e8027004c0148559212a117c22e90d70ad101ce4fc891880cb016c0328d990101) (ReplayFast.packedGroup 6 0xb6c93e40eb821e0b5c6ae40dd81ba09c487f80ea81bb03ac06e83df21fe0eec73c8017183643fc0bf8393072a103c2068e010ac2052a0f8d0ff0609052e2ed8d708053018422d8427084a0f442ad922f1e76363c6c486690292129c0a580290d463b941bd81272202011c11081ba83d30ef48fc91ad211e0a541498f2881d72f1c07582c681e74564210858881d703745e680eb01e62f445e983d706d600bc84c85e1074906866c4829b16b503ce0f48b0901e607c46e984a303420874285821723b6080414341f183e20f0458541f18972198c2f0838303e10f062e283eb0e82387457b80e120fd0e0e207840d1fda1da42808f0a81e72c2c8fc80f3042f01140f7865681e747e457b81e30b8a178407941e9830e2f420a5c45b0295061e22d8f2d1fda156c22d8061204e1e4491783a90297109c25387690cd2123a075cbcd0782052c0c38bd3008a15941f2802f00c20f7c1eb8fe70b821db46438203042e130463e91c10cce0d9407d83d3063e0ea46f1802b01d61e420c3c14b030e0f2466283e91cb61b4c39f908103d1061e2b291f90f220a541ed8187198a07a41ea90ec830f4a1c0c341e9a37a33d20a5c56500c2116c79683f7008a1e440a58149070607a41d48de309de370401541e98292374c022845b2142018421384a7074202f41f081e90aae0e2c7bf87a52526049a1fbd0a1079233141f48e5b0da61cfc91143e9a37a31e21e9c0451ba6018471a855715d60f4c79643e5808a01848fc90270f220a541ed83a91bc648bc015832f1e590f061e083df07ca2c7c7f38b5287cb47e414a8b530b821e442b283db030e1d843a2926487b71f547f943c18aca0184850845b1e5a153c1ed80450782322c26680c90b960fac39f87411c361d2c1f4841d07c90fa6224840709a239f21f2c3a91bc648bc7b484ef0056362414d856302921a421f0ca510c62123a1edd0a107822d0464584cd0192172c885907e878342841e043d38ac617d47f743c9805e15941ef83d71fce170410a8ab887830f7c7f38af483371d9463940f386d20a54813815110ce229c15882bd036209846f6888d033622fc30480f2874b198c1b5859523fa3fb424a80fb1c490dc6332831e86d712e42f0836b1e163fb4696432780c21e448139053054747cc0a280e50fad06360c684ed011d04360218e35085a00ac1fc8370820f04340838b8485071f5404bcab70751009e021802701ca03a40158f2d1bc615f41d48ded1411009e0218027012e0a0c2c0802b01da3cb2135c0c9173907b67a08e7282d70184813879123e604f48298ab705260ea471a81d48277136409d40dd81ba2f0a087c04301321e440308e79200207b206eca8b178e11bc08782c702d6106c02190011e0a087c813879101320994130826315aa0e2406e41ed949a03940d1802a81bb07b42e080dd10ce078c5d941ed97de171406e41918f220184151416b978e043c163816b032105be31e816e82d70b1c0b581ed07be3f9c5cd41ed83da0b1c19384cb058e07b40b580d10b3611bc135438f8e8e1bac75c432782d61e440a48d39170a1cfc3698ec715e909ae03090270f2237c411e87110252210c40a84a7064e34aa0f6c2c702d609ac1ef8fe70f2204c40f68ba884d70f7c163816b08de138c63080610b361e4406888271a5609ac151c2a3074d09ae0b580610f220514813823d23e6166c69c873f04d60c9e1d48dcf183109ae2378c6107be138c3dd87b907ae166c21687d50bea17dc1fc8f2d0d1240cc45d854f11ae233c39c84430b3e11c4469826b0d3a23520b5d0a123f20a54237859b2162409c193842d0bee17d43c887d502d615943e3432780c20ea4165d033245e15da0b5c59b214247e4858879102620a541eb841d1c6a10b43ea85f707f20e3c193816b05964142193d0a123f201848138293052a0c9a1c7d0a10b3601848fc8295085a0fe42fb87910faa38d4813829316120c9e7818f2d20661cbc8d69101071e30620f6c5c121a61d1439e87610e92061c20e81ec85971cfc39e86d30e9239ec0f68b7e82a7141c0a9419183220f5c828846f01561cfc36982a79cf62be200ac73f0e7a1b4c00a8e7b15e50a8e14d80c1075214ac7b4857682f70b2c31e817a850700946f187710e2d0a0614a82930e5d068e03090270f2208f40a2872e832342c403091f1059247e41b4846f0f0204b45e2883b10720a540c882d505b620dc0d1884b0502007410e86910ce1089628c841507f61f1a10cc0ab0d1505ae0828b9482a73cec259410f978e05ac0a982250432043c645828309960324153804301321e4407d813102be1c243a182a2854f0a9c7ee82a2854f41fc5a0410f82d608640178bad09963fdc08586d50dae387438480c91d7a0bfc60f810f02be0a9c026804b064e367a087c217021d086610c82ed975a3fdc369873f213a4142112c22502a743fc5e3816b08de0bb40a98d5d0609054e5cd815308de0f7c1828a4d09c603448a642ed978e05ac5cd8153048200bc7fb810b0daa1b5c70e870901920bfc843815e82d705ac5e942d7a04e08f485887912142018402190011bb60f7401580bd1dca0ea46e78a0885074004585421996163c1460b4177844a428485881770da61cfc8b68d3683db0f5425e90ca82ef3b1c61f416b9fa20b5c0bb816b20022d3c2e58dc5026e12f4869873f0de6))) (q (q (ReplayFast.packedGroup 6 0xf7c0038061005203741249027046e005402282170a163c0c0f6929f20660ea421386e306fe004c1018ecd048e44d419c813b01be30441eb92a51699037e06f8dcb161504ee2de821a81bf2be4844873f0da60f5c017911f1ff239ec7638203173603ec79181411f8a2e1a00ac1b501ce061c01480dd204e08dc2e48015169a373465f401587ae0f7c003806100520374124846f01be028455b909f02620ea484484a91e5a153c388801481bf00a406e85c91a721d14721873f0da60f7c01480dd0492409c11b8425000e059c0e281e901be080c0f891452432480c09d41f1846e079c12e834b06e1037e3a28e430e7e1b4c72d80df04b107a607d82a6838b2d147aa8cb682cf1d14721873f0da609248908b3103be059c12c41b580522f1a0cac24903ce07ec43340df83be2bda014ca8b00520f7c12480df0005064601b9089234e447a06fc0df151505de01b83c482c3483c72b40df81be0b1a084c1cb1ed5037e06f80e787be06d206fc3df005200cc1c083d70b92422481c87450e821afc70e81e70eea266428d9246808f011c01540c39f3a0e9a014cbc307be0374061802901be0e0407380dd018600a40848e5d024241f426f8017172239e48f8836f0146099478082c11df9042606f838107be39bc073cb9b076a42da06fd04b1ef201848f9879121fe0e041ef80df03d2039a06fd0270e3a48bc4cc4029818603740b0802901be0f7c003870b000a17840c88b0081bf037c2f0819107be001c84e40df8052037c1ef8007133e00cc1c083bd099a40341f1873f0e420e1c27b8e89043a011a06fc02907be001c0848b9b0e16037c1ef8029070204245cd83b707be001c2f0866309be0dbc13d86bb0d6e3bfc308800511122d8a084c02902ee0f7c00383810bc204240c883d707aa32c20c8c66306fa12e41f191a71c5105de01483df07022bd4084c00703d100a60bb8029032200141ef8007099a42741f18e290e7e080c369906b206e19bc0848be683230014580802982ee05441ef8007070200a20bbc177077e2e6a0bbd0a115a62bd20b0c0dd02c22f440bb8085160d05de1ea84c107cd058606e800503222f441ef81772006058406e80851fce2c2c1208d89093203741c083df099a0ef484784a7095a26c45088a4b038a0cca0bbc00501ba05dc0c8c191180905de0bb8bd0832300140428b4882ef0f7c06e816100c20e040428fe716a609041228d8913324a5c06c81310a4e145c14f80dd00660e1c39486cf0e4a1c241c083df099a03248d283bd02ca013402582391425058606180dd02ee05845d5808515e905860a084d323763fc47d792b7047e005c0108049220a0a741b48fff018a0acc0b08ed482ef03740028b9b1fa24284602808504e2428458e8a61165d037e2f083a28187037401983df000a037c061800721fe35dc0bb91c51af505de6e28131000a43fc1ef80071fa205245cd875118b9030e06f817701ba06540c880c307020f7c2718c61082648720cac3df01ba05dc06f8191018602a40ca870b000a099c1118f5701f6348c0028033097a46a427b81f1171d06561ef817701ba037c061838103d106460028c01032a030c11e8c0f219204640c8423da04e08f43c8819507020f7c1648d310446027407483d11ed226620cac0051802030c1c083df03d1030e163829900660b5c3c89027047a0f7c1c0829905aa030c10f82731332373c7b490330bee305c864859719460f4418a8269094a2eb42658195178109ce1398298818701846f88033039a314c06142d5a1423fc41da8413002e22b47cb92988533001414c8d771af2375c5388ce48533001414c879102620b547738dd701f6361465583d7099a0e3c84242d585aa3042164c1cd1a610a668508ff11aee005c7cb40df81be43fc16340df81ba037c164827317a5041e0308791074e03043e587a281bf037c0bb80dd00660bb4083926b05ae0c145e9410780660a6416b8106853300cc14c85ac820f0c1461f83050066030c080810719350c161b98ac914c23092176c0df02ee0374197821f05da304401983d70b824574874874109ee38749498304865f0cbc176812b1dcd0cbe00281490f223002182cf251f610bb66998a61197d037e0bb80dd006602a406f82c9060a2b5c176851d23510c1606e817701be0b241828ee701f62f3c25e844f22da1cfc379847b0c8e2f12182c0dd02ee037c16480a901ba00cc17684bd235245b427f873f17661bcc2908b8685db0dcc60a8ac914c230ba164c0331b06390206fc0a907020dcc1ef90a1237605047f883b5047e213400b87af21c60b2444980df082617fa06fc0051af2316406f920c85af3b9c14cc0fb018507c61b983e30e7e1bcc2288fb90f6105de06e817703e20f7c0038d1e83e307c40bbc0dd05322f34139817705d90b565388cbe853303745a68b0b04e70f5c8b14271800a2ddc5308b36842f01846e980451e06128c7f687691e5a155c100c32f052a0a6405d827281bb03745e1402993320ef46f18029211d05fe22b8eee829724bc49e82d51269037654582c721fe0372075c0c91735037616380dd01d62f1a087c0c9174103ae3c89027083640047828ddb0406087c13192cd04ca03ac6ee80d1021e34ac5f7881f103a0b6c16a88311036197c145410f821e03242e5882c821f322c2e090cd1c72225c453873f18da) (ReplayFast.packedGroup 6 0x34821b8ca97007e0154124859b1cc63a841b88375007a01ec39391711a42147c40788a486eb080c872879886e3166c386436f80823e821b5c5510b7e05ca1adc1df02cd0d5e2fa846506ae44cc257435788ca0d4631b83d0868b17dc2b18ec2867329f48eb8b268663401c35a432fa2ca0012193c62512d908a622b822884bf13247fb80c9154101962648eb8802b019400a420d841a097a16bcdd705ae0792173d04f1735096e04582e704b62aca090c12125690c962b388ae859f495416783d0862b31748ea8d7686170fec76e43058af21cb2176d26f17410b5e2ac83d1038a29cc2da8ea91b610b562ac84a507a10b260e285590c5e0c5c2c842c787f6076215dc55907a23a2c24281e483b342a40ec84148503042c14042a9903e228421b889e854f16a48c042a1899e116c751911a8533468c06e4273884209ca14bc5d907e508e63188238850f17941f942819c0a024213dd29f1f1d09ce1ce87310e9a112a138c10b15f509a6872918d0762162c1f94267a53e08920c3c5bf11bd018e1d5818700c5097606484c90c99096e045810b05cd09568eb8d76809b0eac857804d072909163c98c8084873cdc145861d141108f6416823b90420fb4413419580ce065211cc045048508a61ba8330842f34ac54d420187b23ed20fac249073d001e4f7800683e30a4c8fd41ed88d210120f4ccdb000d07967c88006838b175400341bd881e45220dac3d906a10686022848680270ff4009419180b603720c3c4d507e105de2f2915e82d72a0c5b9879316fd059e1a6820504a90196064806482c3078c4ca411d8bbe319a031c3ab0e26011415d90af0a0a0fe4216829b0a56018a086c4db023903fe26792ca8047170c01140e7a33e122c6ed4005800a2fa206fc005181503760028bca818f001462f40bf800a3452032c0051529016e2f28e7e809b4a7c370404b808641bc6ed403f800a3022014c00517b500560028ba480132c0c002c0bf07ae01342e4804b000a00dc014800903ea2f32004c04d0096001402d8177032219bc5e240058096001400483df25522be2002c005009a031c1ef80090492019402d8007002a00fc01d80cd1d16138c8e988b107660c9c0834005809a012c06f800907be4aa4124800501ba2c0206fc3df00120134124806500b6001c00a8055007e00ec3ee90e1020e0ecc6d1829b1c7d0376004803d07be019402d80070fb6044a063c029009b01345e140bf81ce016a014c00907be092401440bd8812112202dc3df009a000c025404d801e0022025c015178d00fe01f8a7115ed00fe57f8015858e00241ef801500ca00fa014c0651735005600482c7002a0f7c003805b075a36749084015800a2f240f28008802302f47664009951600a406e80150b9e0024107802f1baa1b543698e1d0e7e079c25b8dcb1d2a405403782a9064a012c026823a80132be416381a1017e00440208e5d005200245d04011802202fc004802901ba079c00a85cf04920f7c0fd80c70342037c07f83d502c103fe0148541193d037e2b280d9214231bc92240bf801200a406e81e7002a173c008835701be4284813823704b2395c37b83c307aa386c1508d668023002401480dd03ce09241ef80df15ae07ec05f40098052037412480150aca037c3e0800900c2115414a841b204e428401480dd002a09242b283df021a41941d4903501fd0026163800900224494020816b07be059c82e401182d60f7c00a85650052037412485e70b9e0ef4008416b8012377406fc1a1173500261ef80150aca00a406e82490bce173c004922c802309240fd8344801300a406e824902d6037c0b590a10012061c0de8ba68013428401480dd030e06d40de90890e7e1cf43a08e1d002a00a406e8e1b24c210441eb80150aa200a406e84510f6200440048e94837b0054014835b01b906d601480dd002a173c91d87411c3a063403741a180524a8c06e41878052079c06e416b802a159401480dd07be09242f385cf0329059e850802918fe00a406e80150b9e133473587450e8e390c375825a82773c1c7b3411f8092028200ac015058d046e91783d0802b005454540df8086044a053c249065a08c40f381fb1341015e3888f7a804f0924196823103ce047a00acbd100c206d401480dd04920f7c00380150276010c0138a810a163c0c1148f27253e061c1d483f900ae0dfa013c02901ba09241ef800702d6010c8068061004e046c1d48e3501be3fb42068f2d085a1f547ce80a681bf010c030802b1412059c78c80df09d9046e0b5804300c23e24015811b14123fb41008f2c8237010c8068f191ba2373c06fc11b0341009e013802901ba09240fd81e707be001c0b584e301be31840de40278052037412481fb03ce0f7c003846f02d6138c6308027037b0344484818d81922eb2013c3df000e010c124816b18c2138c0f3900d00c2172484489cf0e8a1d0435f8e1d037a0ea471a802b031a0a0414d829703a23dac013814e837b172428d83a10616271a0b5c04302d504ee00a81b502760f7c01480dd0492001c0228112830f378c6c7852b037e06f4149861d044e0a1a0b3c3971f5200aa09dc0e7005203741eb8af908f22eba06fc5c92122321200ac02901ba079c85083df000e00542e89091175900560da802901ba005481381e7046e106c2e483d70406395a00ac1b5084a)) (q (ReplayFast.packedGroup 6 0x133c1ab8563068a0df41508f750d1a0fd210fc21f065507160e283f505aa398a1cec4830b210e6e1d78a8a871f0e3c4b0839992be14dc4b1438f9456110c21b8a6c870703642be85b507a10dfe305862486fb17dc2f7841686f700bc1bbd1d71dd6070a106c1e70eea3ab41064341a3e61c640514115826e0452121c44f048506d61a080ef029d002e00581b51d9d0dd62f6918886a30eac88841b5800206d21a3c44f05b10b460b782d08687441413c421184221224781433f8faa025a110c1f10cca088473b83650cda37f42ae81fd057e3b4219ac6311b6d0cbe0bd8147067e0292008d0530022025a16bcdaf03e20b5a17bc1e303ce31aa16bc06118421e4425384a507523da468642c59dd20b9a15dc95d007d0426084829c85372dd45428b3f0e6e2e0a0a1c1e70961050615d80dd21423ebc738814300b646ec0a092b90536091a15dc2c505763fc2162c4d922de037215dc4d9028212d4341829b221e46ea14dcff100ba01840a08e511ce20a6a151c2b706aa0b1214dc4d91fb509a62c580d8848712ec8224113808240040894075878e01d431741f98ce604fa0d7c153072d05762bf848e829305740a492510686029495c82468343136c09183f4830f0a6c02e86528303147c0c3416d9eae3e5c0b68e6c8187099410f80c28273119c0a4813882f3177c73041358bba09da026c1a10099048609087528247048c26e86671f2a3f241b3845f026a0cc40c0413582461aac17b410795da33cc6bd87371b0d02f603380d0811f03740218f05000a0b4c6eb809904d2106c0fd8c21026a28240478f79048602f42ef83f50b22156408381af014a2b541ae86ad13a5023e2ef80430132106c09a8a09017a375c00282d304860b3c1fa848b011d02f62c3858d091a02f209fc3d9027d04d620d85851e5a010c04c858b07ea121400282d31cfe12cc095408f825605e41ae4005800e010c8c380070086001404c85df1cfe047409581350f3a001c00285df07ea3c14474811d0ab2023c34784b314bd023e6d883ef011d07362ac81f8826b001400382690bbe0fd47308e7f1bae010c782847d03f623a420d809917aa041c0518135014a214c02f86ad257614bc0748f2d0b0a274a083c5df1cc2047473f804301323c1406692b90142486400f812b01f20f3c27240cd9f3a027c1d382a30ca5030e8c0812a800f1594003855d019a18c4061832f0b21030e0618006819b157411586590b2e030e6eb91b4800f001c0618a5b0009030e08e8006812b030c0514007800e2f1202cd0070d120d1c052400781ba001c2ad8559232e43248c38119002e028c0508059074e03047ce917f20660ea487b83b880b3037400380590bbe461c00b80a1003208ac1fa8599094e19ac88188a280b315f4730400781ba375c1e880590be217dc7618469039a03345f58bd50bbe0fd415d85150c5e164434786a71cfe36c463e8007020e07ec04a8b7b02022e2a15dc3d100b23b0c23481cd019a177c15d8017013239fc09542bb81463e740db83a6812f018404b42838ca601740a78996839b465c8c38017074e0a6c14185e303990a0e1159130839b071432940cd801e3d5c2f18daf039a43543b5405987a20aec02c8351019a088c7cb85e303e20cd400b85931b9e1dc43c840cd85ae342403082830f2101667318e8b209a01547508059019a03a406143718bbe0fd21a8c3990772177c1f94335877245fa16bd0f72192461c08c801708da028425284a907e236bc04b83b885770f440f28bc52192461c08c801708da0b540504007800e0aec85682d6855b1144512428fa16a3572139ce131b8501ae0278033069a3abc03542018c621ad431c8350817b0b1c1e8405387b209ca028c5f12451003621584310be20a54312400b88420f6420484bb089e1c7c392872b0e921d346de8f330736080424f8447017a11dc005800d00a2014c19a86290bfa0ab48ad8377051e139c2f5435f889e0d7c364430d8bb6090473c80a51ff601740a38f52845b38dc40a41ef83de245c500844313ed07be0f78915087a27f20f7c437086a247a0dcc89f115210d4450419d82ea066e45c88cb088620920bac175118210f44114175886e10d441740659fee1b5c3848064807f00fc2118bdc82af07c4589814503de0cf209fc4210ebe3cca059c19b1675016673180551d1600ec0b4870d00f500fe54b80b306e2015401f803d0aca09242cd8ea123e63e74123805523e63a8414987190e1a01ec069904100b217d42fb84030f8d00fe01f80550aca09242cd8ea123e6091c0eb80cb21ea036469085530a3e4af446c40b3952e0dc469880dd00aa171c124859b1d421c348f98f9d048e075c87a80b3027e4a2c43e413f8492166c02a91f30196398c2e3815707a204fc8da858b0b1e0fd41f988e506ea129437f822d0d1216d445f82d311ce036c077860302ea225a09fc59b04923a8402a91f3048e075c38685df027d055e750805523e6091c0eb870d0b0a160409fc8df10ce14d446d40b39d42075c0e8805523e6398c01e8dd7027e055c01581b9044e06741e885850b0206fc05987a1208203940558b7a833b03b40ce41b9807a21fc0dc830d0afa186c1e88f1503390dd674580550076398c750870d23e605b403d8da5048d0dc61b88ac70406093487282490f32166c01e803f0e1a3a84393917110ca) (ReplayFast.packedGroup 6 0x6c0078a8b0efa009407d80e901a203b41e883751efa09ec852874f015a0774130895b03de1ba410a40f782d62e02056c21b035e243429f895e804b0d940f885e507ea13840a28147001e009413c80ad0d3e0c4c06891dc815b0d9405085e507ea13841958145028e07c414e829f015a051423581b500b20c7415a86b2815b006c195801d184217941fa84e1014608dc012864b06ca09e416981f10a5e468c1e8874f04f60e5c00c80f7060202b2076ca8b0192088a056c00f01a22a2c12480ad01da088e0c68217175216945d140ed81da086e4b2890f0a6a2582076c0ed051a1c6c38081af125a3bdc4a641af8a6214e448540ed935624ea056c0c9217220b2012c3650efa028c050801d184207c429785e507ea138419582fb2346051400d800f1c6e09840128319036a0f447be90a523622a2c32a869f0cc2158c2fb84eb082a07bc10a80c9015a3e0c14d838f0ada20b2056c8f511e610d447d4025828a0ac47be401d8446006c0a2832b0436409c3c88061216217948d1814703e20d6414e81af075240cc91785ef0be6016400e82bf06aa098435983d1015a19c200ec01d044601843c8902700360514195821b035e0ea491790b103e20d640a3829d1b9e40cc2f991a30bca45bc1e881b501d201642f780250d3e19c43be878f05c9009635982b5063a0d74683401d844601843c8902700360514195821b035e0ea491790b103e20d6481985f3234610642f2827907a203b46f18473005a06d410185ef001e2a2c00e877d20020344338828b004a0d742298d10804b34ac8938bef124e24c41708950803b088c0308791204e006c0a2832b043606bc1d4922f216207c41ac90330be6468c2f2827922de0f440768de308e600b40da80e9089a12e410185ef004a192c00e80ab0ce241141668d5f05762fba134d127129d06be0a2801b065609a421683a10be217dc0d7827c84d307c48478f29235908fe2108975128e113c1dd4223801e0ee4143421b8bca003c87f876a835f01847f083a880a7013c02941a39ac602145b9414580ba0514050414b829625a4487853b12c9052e0a5890d0a6e24420a5c5390a86259a00dc1470bc60cac1348145047e006a056c0e9036a0c62012c00f0346011a00dc26922fe36bc2f181e903e2003c00d83b9240a409c01283d10faa0ea46e785930b2209841944025a2fe003c0a3801b077248148d1832f04d204dc0a2832b1b5e12e42f181e903e22a2c1e7855b1ed20ea471a842d06b21c5c2f880fb004a1454097800504460a2c13c859912b6190c05682ed174e11fc3aa877f079902b600780d1151603240a580ad02a714c429e8966815b246c49582e91271009613485e3043a055a00dd1a304d204dc0a3917f0bc607a40f88c210a5e006c1c58025011e04bc38b83cf058d00968d18269028a0cac2f181e9028e07c401280ad09ea105428c8359053a188c02c821a803709a41958c211f0a07b400d8019035d006e134832b028e30847c281ed03d207c4297808f234604dc6d785e302a60e5c097801700361c5c05184f5079e11ac7fe859100b2098c34f821a82a707b40a942698656028400f80171f2e09a419780f1036e29da134c1470bc6028402e823f83d2003c11091050cd9051e11f8147014908ee28581fa826b090409a422b8186015c0a0803b001e038c3ed41c787da071c87884331181071e21a84391175030e1d781410746015c545814d014a028400b809b013204ac06180eb222a08ac18780d103f6071c6078be1099208ea0e3c057029a02940a083a30142005c04d8099018604ac88a81fb075e2a2c075830f06220c5c18180d1179a13240e38bb1047708ec1e141c7903a20c440d881f102e19140ef90c4829b2a2c0a080eb09aa015c0a68099002e028c6ed83ad256a02740a083a307ea0fc41348265038e0ee4199858103ca0cfc1e84333983a104c0688c53076613e44a541c780ae053495a8ddb07ea0fc41de809d0132005c051826504d2104c0a080d121920edc4a48905077e252a0a6c14d0282034454580571f5e0e8c24c812b05a6445400283c11aba0d4420d8303062e0c4418784d507ea07ec1e28a0905de10bc3b1860d1d6e038c34986250526091c0e3833303ce24241e4c433120d0cce0688a8b173a0ccc6aa8d531a921e4c66743338992102c22c8933218a24a20e3c953120a253449181e7038e168419943c587ea3ebc70883c50956169c13d83d0878b12bc23184150c1e1ad21e0c4d507810f0e416881f04a6205a1e0c41300ae0e8c0a0812b05a6001488a80d107ea0fc406c83b71292252c1de890513360efe65084c915690ef60fd920523b10eee8938d68876f015c88a814113360eca1dac2d106350ece0688a8b05ea07ec1d8c1e7102d0eb60a08f6280af05041d181290e2207141d8805701c20eb454543b181a20eb6065817080af05041d18056874b079c59041c5875e050404583a30252071408584c909aa210a0e2c3a3038901c6128825300e226020e2c141038a2fdc06580d1074a2a2a0e2c08b02820e0420983ad15163e646fd8129076200fc60881c51eba303a1d8c409107d0eb61d683af82822e6a1d6c14100ce03441d183a58192022c6fd8f7a874704e419592688223343c0888b50827304e406e439f9f5e10ba1a2c67d163d0cae4cd80dc85ab17d41a242a18e3a)))) (q (q (ReplayFast.packedGroup 6 0x3c54580c704be003c54580071fee1b5c38485e50116006c6278ebb1cc2068a063c00f151642ec00340318062037c0bb80ed17f500c606f800f0062090400e85dd014a46040a6403180b6031c0078a8b000e00bc07886d10daa1cac70e80f701fa00c403282ff01f304c408f40f1818e003c5458007005e03c488e80f68063003c54591a3006103de0078a8b1966475c65340f18e6a1b3c644800f1516001c017801b0386468c18a401d9d020072063c0070036003c54580c718ba03c463289e700b62e12078c01b1336031a076c0df234634c400d80070f0603b400d8b9481db001c08281411826003c5458007005e090a025c01b170a001c043800f151632bc65482ad194900c612a8d84803b17740784007803a03740038e79002e3a048d1804a803b00c406e8007048202940988e79009207a474090ff003a07c400d8b1916ea2cb47bf817f16fd00c606e80071cf2005c12080a51d02177400d80252302012c02b400781ba016c14c80dd0062266c003801d0036003c5458d2b01a235740258413002e028c05083a7026203048b784b905960ea4602823f182500c600e8b0901ba00c461d8056813f01843c89027074e027c0608d8a806303748d18030808f06dc06e4031808e00c4585404781ba36bc2f181f1003601843c8902722be47cc04f83a9018238d48d983a706d2011c10e8342808f006c0f8800f07ba011a018c1f10a5e2c0406e8daf0972006c0078a8b00622de458a845712ea04cc02d8b2880630bec06e8daf0972178c00d800f15162c3c027808908a22d3c114813f0b3a05f2003c01b1b5e023c0038f5702da0b4c018409f9b9e3da41ce82ca803b03742f280dd1cfe007407c809e803b03e407b80ed003a037400d800f15162de458b8b2b020202242288fb316da457c5b980f1144a2e0207cc0f701ba03b48c0801d160d03de06e91a30036126407b879100c20e9c06090ff1b160b2c81340f7803a2d2400e8b1f001e2a2c0278f6f003a006c57940f183e2006c1208e79014a01742dd40ed8bca037204fc01d00ae037200ec0dd003a1794800801b07e6398404f8bb320960a3c0258017014639e405083a7059603046c5800f0771027e00783f3013e0e041dc80d7803607c403090ff0f22409c1d380c11b1640cc7b483d1234629ca04fc09f2002153204fc2d3003600c68d1812a803b037400e80308097006c10f809a8063468c0078a8b03c613ec06890010aca07c400d822b1aba03645cd80c90036003c4b0890b0b7e07f40128dc511fe37bc69b401d81ba40040f8801b001e2a2c00e803104563574012838303fa0582018d04b0bba003c5458bd3178a1e4c1098bc912ba012c5e34025852a3dc200fc815104e056440f401b8036037200ec0a1014a005c132809a803717948d1832b001e2a2c1fa84e1003609040528131003a007c00e801b028a17941fa8241061a07c41ac813503ba02940988e79009212e48d1832b001e2a2c064802517760d3c5de4025806201b4362872b1e662f3a00ec01d18422f2200fcc8509720d3c643401b8bca00741fa84e11842468c1958145003607c40078a8b003e03ec6ed8359004a035c04f80ed194e32cc39b8c7681db320407880ed163903c60438c8501da31d41a38c7881db1e4c645409f803a007c06b81f1028a468c07d8ddb06b20094610832b0036003c545809f01da03c408589e704ae33b2078c01b23460074610801f01f6376c0f8814506b2009406b800f0656027c076852f16a617940c040ed9692042c6bc8cef19c9027e04f8b75021635da06bc14503e2051c14e91a30bca0fd427080fb1bb64294055409f9516041c4f3829a803f05140f88359003e009600d801d184217941fa84e1001e2a2c064809f028a051c0f8829d01ae009204fc00f151640045d5809f0319035e2f283f509c2308400d800f151642940c68217013f09145cc4025803a003c2f283f509c2308419581450036051c012823701d9009613b8275220a08d200fc1f1028a179406b833d004a051c078836504ea027c00f82bf0211007e1958025003e179406b80f106ca09d404f80f907ea1384007814503e20cf471b815701ed03e602c8eff0c7203e20abc025003e007461085e506560bec8d18d95060e03e423490a9033903de2f280d707ea1384007814503e208b419e40f18bca00740a281f101ae106c012832f01e20d6413a40f18bca0fd4270801f2346027c09780f081af080c0128049003a30840f8852f0bca0fd427084b906560bec8d181450036051c0078157014a035c1ac827703ba0a7488282bf01ee1df46ed838901d21acc1e8863700b103de54581af02d6065c07b8b3c835f2a2c5a48197805e18ac036416b8842014c4ac853712ad035e00780d71c6e09da0abc01d184207c429785e507ea1384007826101a2205c41685391055036e181832e804b007461085e507ea13848d1832b0036036c00780a3046e0094197816b200208e40ab826304c2034407680ab025e23bc47c88fd11d623c41918fe505b61c3c8a34157814217940ab416b804a028c11b801d184207c429785e507ea13848d1832b0036003c0cb80d101da05aa0cbc0a11bb6010c07480e500563e4c1e8416b846a02ac09788ed11ee065c28f8702804b028c11b80a10262007461081f10a5e17941fa84e109720cac17d91a3028a) (q (ReplayFast.packedGroup 6 0x4082056c007231a2a2c0fd80571842036c00984e101a202b40c685c70329036e8b8852f00be028a009c3f50bbe004a063c00701ed027e103885080b338447d79154804300844844027888210ec4dd40218792241200bc2c10aa9004e00383f1231a004c02b83f50042005c021838d23e60284329832d0462480c03986ab0d3a009c89c80da804f05ec0134021800e015c07683f1231a004c1fa83ab072e3844010822f0836044402c829102f6383c013c007022208bc54591390d561a740138faa80b3377c7074021800e015c07683f107560e5c708801300420284051865303a20a4c0158ddf1dca02640634021800e015c1f883ab00260fd48c68a8b00be01641488361048e02940108101065a08c406d861d1a76099c091809f103104060038ddb14c61f0408c822b0505036e8d883b480b303b46ef829d00420cec08040218cce1854133401380ae01144bb8059004203b406d8ddf01fa004c1a0805f05560a7418483130203484c35a83490149004e00983fd021a02ba07ec007037e3d9c0c4865281b7001c149827f1ece194a010c00700b225dc02283f100ae0fd41d5923f004203b406d8099046603de53a82ab0ca5036e06d813b23e503b6003818681b70a7402f92b903b63b9438c4021800e01644bb804500ae0fc41fa83ab247e16f48c68a8b052a0a4c708865300423d9c155824f01b6187415982331bb644ec35a867301da153c13d8121020103b61e8924106150166003897700ae0fc41d5918d0bd23d046f08e1101de37641aa81ff056e03b407b902d01fa029411982011bb625dc02b83f107ea16f41d5918d151641d435a867300b2050425583d10a9e040603a80c9031a05cc5d140fd800e46347a080ef00ae091a07bc00701de015c32940ef80be072c05140ed800e44542f48e111bc23d040ee8a8b05260adc15882bd0ca60124816820301da03bc0a482d505a203dc33390a881ef0c7407d824b01c201d2077c0070506043494f8519044a1a2430a86b481db05040d08185062e14649314081800e0202075c4c309762ca206dc045055d031e118832d1c1d027e003826b1a5603846ea86d51c3a035c61180c9174501d641788270872209202bce2f1d02001c8c6805700ea023c37a841b132628246ed8c1b018e122c117823907da2a2c068929f025614b406d809f03ba02b406bc00703ce09aa04fc007231a1bd40688ddb1412122c1f689930836023c25c8a8b01623d046f0826d0d6619cc04f80c917462ea45d3804f089e04fa04fd18d0dea0fb4068809e816302c440b8d2b0192274c2e68b9f0d5a44e417940c7800e122c1f68a8b222a0c3c068929f03f614b405880eb078502c600380f080eb3a0426d800700ea04bc16485d9231a034454580b103f61c4c4bb83ab1bc24a7c382800701ed02c603a812f059217648c680b122721a7c06383030376001c19680d11516035c48e81431201035e0038a8b04d634ac2e680a6818f001c09786ad22721a7c8c680d115160c6c11880450e2648cc1d584f1015a09ac69581e70b9a219a058d18d01a201d42ec812f059202c494f80c7072a0eac60d852d13a5031e1c68a4e8163001c02b897707220bec118832d03dd01d6003918d151613842ec84db016225dc1cb80d1002e07ec05180a100ea08c419680c7106a16bc38880ab07a229541b080ef06520c7a058c00709c2463406880b10ab2157c2ec8a8b01ae0eac60d852d01da378407bc09f04d634ac2e682f081db136c27080d10bb22a2c07689d3000e1ab45bd80f184d602b2076c00701560b4c4e980ad0d5a44e434a826b1a5617340f389a3135a275456d89df0c0e0d4a063c9d3015a1a7c0638d2a81af001c270918d09b61c4c118832d03f625e40558a4f0d5a0a2434f832081630f442ec84db09c2015c8c6915f016101d60038074818f001c2b2832d046221ea058c00722aa306c1fd8a8b01a24a7c0ec84150a5a183c04f826b1a56173453588e30a6610f4537409f813e25944b4853312c1027e0a98398811b157c2bb4057811a282402b813902821a147ba8667024d0236755822a80cb37fc051405b800e0bda00ec0070461006e0038afa801f15ac59340078656019402d8191190e037400e800f011a178c0f4822100362e14003800f151631a46408c7d212e02c2046c0d701b9016e06e81f1003a178c6d781e90036087402d809f05f247e202dc01d01ba087403285e322fe36bc0038087001e2a2c1dc8211258a153c02d8ba7175213cc5d1406582a203740f8801d0bc645fc6d781e90036003c03283810119019606e91a300ca003c5458007003a03740f4802f1a2e34cc0bb83771a4101960078a8b000e0544017801b0f2a3fdc03286d5026238748b480a0811b0ee416b809e810b423c8d690270f221f5408d401d803a0372025ce8117a5007602d801c8063108424d8a66803b001c00e91a303890076018801d0aa2006c0468b85010a05dc003800f1516021c8d1804b0452320200ec08d010a0074645408d810a00740bb808d1a4e001c0078a8b005e031c07e8f72803b05dc4cd801c818f003c54580070036279c4cd8c3c811b0214046800f15160dec003408d82ee006c61b800f15160324003802f01fa023436a86d71c3a1c2417f8049014204c40af84b922dd02160038031010a468c68b8c7f0036001c8d1825b0062) (ReplayFast.packedGroup 6 0x4d60038d548267001c5ee4127800e356208fc00717ad046e0038bde8053001c0144117800e091a088c007188d04360038232820b001c1174103800e2f0a080c0071a9103f60038d4e81ef001c6a540f1800e2f62073c00703fd036e00381f6815b001c0fd4081800e2cca02fc00719a101660038bb080af001c5af4031800e2d5a007c00f0062106c10180cb01b6001c02b800f184200c46ed80fb0836080c6ee89890282032c545801309ee01645ea8cff000e191c5ef8bd922b212ec18240598196079c5454057800e004c02b838b001e050461082fb019600c420d876f011e2a2c02c802703ce016e0038be080b313840074057820a003a018c00f020a003c27083f50b7a001c1d58013001e3a0487784e101962a2c01880590102050417d838b09ee016c8308b5f01fa015a02dc0cb1516079c02cc007001e05041d582fb00260e2c0658a8b0062040408180ef1c663764830819a801f032c5458031002613dc02f83ab001e0fd42de805901e22c9c02d8b2f20260ce202dc00f1c5d0166003800f07ea004c02c850d00be0e2c1d580cb1516106c88a876f00b60bec01385d9014e1d8c310862505260a441418f7901ae079c0038c91191a323c25d8052814f032c068405b8026016400783f50a161414286805f07560d5c2fc85d905a9003e06580ad00be0fb4007800700b2032c545803100be0eac009850b05f643bc286838b00b603dc05380e71926171c65940e7800e029c2e685bf1929029e00380a703ce3244646817d1929029e4e189cb086e10d448789cd13b9016e003820308360d14596400f800e017c1d582fb07da004c02c850b0716032c545803100b62c840788b2d001e17344e5834501ed016e003801300b2106c0d980cb0ede44546ed805f07560bec1f6850d0716034402d83ef18ce017609581ed0ac1016e60d869b0d2a3a9c34082c30256051414e4059800e004c02f838b0756032c545805b03f6029c047841b1bb60bbc51c80b9004e0fb4073805914c608bc0688119061e0c4418b846d011a144430686b305861a042d8833700ba028a02cc00701ce017c009838b01962a2c02d81fb0756029c04782ef0172009c1f684b921de03445458059042e329c0b58cae80b3001c0fd8a8b00b603445ce80590b9a272c21b890e81cf001c02f80130716032c545805b03f60eac053808f05de02e401380ad899e030a013c9c50c1a2734010c021004e02b44de40b9873e0bea053c0a70bbe001c05380cb1516017c1d58031164e013c59081fb00b6004c1fa84b9017243bc59785c705c502e62808b270ab237e43ce8db1165611340fc40a7800e017c0658a8b00622c8458e8b2d0b9a029c0658a8b00620eac59387930221017e0658a8b0062017c0218af480bf001c0658a8b0062004c02f81fb0356106c58f405f822e0f4414b83f301720184009805f1c0204341f883930c32142c08d80e70a0a144c2b1411787e602e4030801300be380408683f10726186408d8ddb222a039c2828f150255043605c80610026017c700839307e6032c545803100b6043408b8b26821b0fc4009861907e622641e8848107f6023c51c810d045611b2086c0071bb6106c047920a8173004c1c9861907e20fcc05180a11d0604c405c889907a211342528481021a023c6ed8ed901d229ca086c0cb151646b41f884b900622c9c4ba8b2a81730fcc1c9810d0026028c74180a10236106c6ed81a50171046e8d680cb151600c459380f1022f26d428f81118bb22cba086c007014247cc009861901962a2c01880ef03f606ac0d685e903fe1a5c282841b056e0ff477285f9066a0c840b782a3164500c60188b9b00ce079c0814109821210cc21b8826821323142208824820f071c46288b9087e232a082c4e107e1040e003814118420bec00980db0206216c0778deb1bb20c944104103800e050461082fb00260e2c08080ef1bd637640ff82b70ec605d40dc83ed04a2232206dc14118420bec00980db071603dc080c85f10ba10cc270886081ef001c077876f1bd637640f740db800e216c3b7887280db001c03380d11a56244c3b78902809b01141d5804d211d00c60188e81000e31ea018c007005e019c00984f70062325461080db191a147c02791d70e661cd435f86cf01ee15240368547088616f42df83f319260e2c11d89c081ef001c8eb872d1c36022c27b805b0a16324c1a29150806300c400380f70282004c27b8c2101b60bec27081b707e20fd46a68d57071616f48ac842101fb147c3998a6714ba1afc21f8cac81ef001c0db8d5a806300c4043c00717c500c6003802f010e004c27b8551184200c474b84dd2052048c08b838b0b7a2f546fb85750eee300c04980fb02061244620844d144900c6003814118420bec06d808709c20fd42de80f71a923544573836b00620b6207bc0070aa2050401780871c962f541b3811501ee13cc5ec40f7800e352c1568c4481e3001c1d240ad886e271a02cc007120a270c13585c70319015e8ac91d71701004e0038013015a1c4c1f680571842036c022897701e246344e980ef1bb2274c4bb80590eb606c4298920081e344e46f080fc815b001c00984e101ee02b48c681fb00ae308406d80071516034407840f7a31a015c6108013000e0fb40fd80db01ed02b6003918d03f6015c61080db002602b41f680f78d52))) (q (q (ReplayFast.packedGroup 6 0x3b404b8fe1009900ae01e80cf022d008e06e80118046001c015804500aa031c01d80a10132026c7d080b5024a0e9c044871d230200442d482a080230dbc95a804100c2409c3c8801123e6010c029814f07ea030405d922f00b50116015804506de01040258ea70021012e003910709b60fc2022c023017a2e6c0568045020500ae011800700560224115804b0206079c056807b0192104c06c82ed194226fa03dc0bd102d00ae0119115010202a403d8007052e441c02983f5240a028c05092b513a24454020812b017a03a407283d1005606a491781a500ba02c203dc0a9222a4ad4020802317a2001c083822b0226441c095805d00f6035406692b901ce216a03dc0bd000e441c05280e907a2153c03d810f104102a695a80410046015406380a1015208ac06640a993a2010402a80a1016a47cc02b92b50046038c2ec814f01ca00ac0d481d3034a018c70c82c113a502260838105013600ec08c81028097015401d80a123e6026404d80b5240d008e5e8800701ee044408f803b178e04440548bcd02060dcc0a08fc308121c7c0118089179e49640254023984a008c7408c3e8223044408d800709c2441c1f8411ba56a010402a80c7014247cc740811a823f026c31981048223050495a811321aa044208dc15302d2018a07bc0070242397474b80f7220e00ea08cc1e7015a214208bc0d100c5044602983f4811f0544237808f082602f46958822820f080c08389d102062f441048bae820f2be45e8820f020503f638e84cf000e0d5c2b1866706fa3dd207bd02900a6048a05dc485212902d614a80bb016a1e8c031819f02bd014e029902681eb051460d829c8187459c89f4069818e035401e806905720b0402a80a101ea2dec2d483d10faa2dec0038413018503d60038413029220fa079c37f1bbe3dd2078c22b01b903561498291022d031e02a80a2810b054c063406d80d247d4036405787360212013c14109ba0794013805680cf019c06a40e780ce039a06dc06701b502b603380ac80db01b4545406980d22a2a031c0631515020e0418a8a819f033c54540d183e62a2a03cc0791515032e0f58a8a807700ec545403d807a2a2a02ac0551515030e1f68106817f1abc0e640a7841a040a04fc09f0205023e2379298811b09cc081408780ba3af2040c32f059d01fe37d810280fb1dd4081407b9f7a040a036c05500f901a602a807e80c7015403d405d83ce040a02dc06107510056033801480b30584099404d80c20132029c5a900a5009e013879080af0fd40f2815d012e03b46f64053a04e1e4403085ab009b0ea43ea90948087409c153871c8063047c0038028804f1f5404b40138f3a05b2007c003017d001e6108013000e00c460d8e010196106c0a38ddb011e009c0078151151603240268157020a034408c808d00863e1c0a5404d8026001c20d8ddb011e013488a81b3029a015c11c804307ea014c34d8c0d06b9015e753803080a7003c0a88027000e004c018829707164454282850d18420bec6ed805d1b61010e2ec8031804e001c61082fb011e0134007815101962a2c01880c9008604fc07b80fd098616fc053823c8087032c545804f000e106c101808f004e013400984f70086015c09d4043801e032c54580c90026308487780071bb603ec20d8147009a130c029842101e61d743108407022226948cf851f155900c6013800718420bec6ed80fb0836080c021808f009a003c0a880cb1516004c27b8fa1023203440ac814d00b600c408080f701fa12fc22786470aa20db2018c0cb1516013c0098c2121de001c20d8203011e009c026800f09ee016c02b84c3084200c44a040578dde049a018c16b08420fb44aa4007800e013400d402781962a2c003804d1842016401880e300ae003c00980c90e6e020426a850b004d0166115801301c6023c61084cf0e3a0d5c2a2404d801e032c0a880d101962a2c00780c9002601346f58c21104220bc0e7838b1056208c29b843f047901360658a8b001e011606483b0804f0d5c16a8ec4800f001c00780cb151600bc0a88013009a1434282850b03ce016c01380f1009e056403490bb06f6279c3638133010e2bac08d8e1b037a0112013c027009901161e8854f009a01142678f7505be199c941404d800e032c54581e703c60162013c04d00c5001e08180c308de003c0a880cb1516004c068816f004e0e2c20680071a56240c03680ad035a37ac10383cb0416141449289430cb60a9407a8944800f05440688a8b000e42ca013c00f02a2032c0688a8b0026009c00390ea804f05cc0b7800f02a2032c5458d2b01a2030c00984db02ea05dc6f5802682ef054484d41758196004c0ba80ad05de10ac1d5890282eb011485782fa82e705bc007815101962a2c69580c3005e1a1407d8f1300dd030e0b983ab211e018400780cb151603240614173801e032c545802f02e6064c6004173805e0bf436386d31fea2f32061c00f02a2032c0688013018638d44818697015905be0658a8b1baa1b5470e8ebd001d001e003823a819b001c0664095800e025204bc007012d05b600386528023001c0084121800e04820b0c00704e1057e00381c882b3001c1354157800e298a0a9c0071ce505360038bd48293001c17a4003800e000a0a3c0070edd050e0039060827f001c6a6413b800e355a09cc0071aa1) (ReplayFast.packedGroup 6 0x1b443a48bf3246e2fe2009c003001a05440a4929b01561e3c0aa810b0cca3d1c03780b3044e41a2005c00300ce001c01085df0826015405080c7001a006c009800b02e2055445f882304a647d442e400b8006001c02a80a1008a00842ef83f30736004c02c800d0826054409480e907a2153c3d98b4f160a002c5804059800604c4006815116d61e3c5b68b6702e2113c03b812901d21e745b740138006003401085df00ce006c003841300aa02840a888bf129e094c3c7885d107e03bc09480e90025006e001803100b20de400d40678006001c01085df07e6104c022839b05f60034033807300b200c445c8779028501ce12888be80cf000c10180210bbe0154003800d02a20524126825110ce0864077922102d900860838003000e104c01080550142031c006815100ce36948fa801d02da21d442885d90292094c43f406f80064a6c140808080cf000c03380070826008400e81c080cf008402a80a1018e001c006815100ce000c1448413001a05441a58107003a21d40a4834d1032028c0aa869f106a3eec16e40679b4a005a020c6610c3d00860018007082600340a88045002a051401e80c7020e016c2ec8021008201640aa8067104622fc0698253057a2172033c00302a21e3c94d877b224d008600185d9000e104c02a80a123e600340a8834b025e03a4072806510ea21fc0a4825300422142032cc1b0bb200f402a80a1018e0c5c0d48063002e16c4359405b80aa47cc0b681531b4a018a020c003000e104c41f814900aa47cc1a585d916f6008606880f4802b000c01e8055014204a438883a7016a041c41a400d800600540458b9b01ba016c018800702820d2c0db84e100ca0154050800d02d2041c209802103ba018c041803d07360bec08481e11176338425d8ce28043000c02a9043025a001c20980a102d204f406384e1028200840778e3d057e41e403985f5062e39141984021810600841cd82fa801b000c5cd80dd00ca01540509043018e138400a808b00b6001c1a58185149200348fa8832801b000c06e8b9b00ca0154821805b000e005404584e10696292420981b7006205040ee8b7b107e210c2ec843f08662124020800d108101960018b9b01ba138400a805b000e0d2c0338137022a060c4ed806480cf000c5cd80dd036e016c0038bfb00062e6c06e805b0062005410780070116292473d86d91c8601742e6807f04b208dc8138bf280cb2e6c00a8e7b0daa387401780c500ca05a474d80a080cb02dc02e8833057a019a00acb9b01ba00540db8022802b000c5cd801501b9014e0018ba68097000c0554049800a008a022c003045500e60018d16804b000c01f8134803f0374001805b0091005602d8064801f000c07840098e22000e0078009004a023400780250072002400180fb00a60054363807c802b1b4c81b8b08801300540018009000e007c0928afe803f007c00780c9002a00c4004800700a6011401c8b61069a029a022c00717f50056004800700a600545fd4029841e09ba00ac031001e375436a8e1d010e007a001c003001e02f400a8025801e032400fc009000e000c0218ba0802b00540078025003e206c0d3805d102d007e01288150012007c175881f0d4a319a00fc025003e00240038003001e014c3338bef011a325a012c009000e000c07f84db07e2124c24b920508c2012c05080251bbe01d200fc009000e000c26d8c671d4e0fc400f92050d4a124c9658461012900560818053013a005401481f5103100a600a800f0006040c04e805301c20f2c0018009000e136c63383f110f24814050844511021a742498497259611840128dde802b003c001809d00520054070806f0152027c05880b9008a214205cc00f0006035a058c00304fe2e6204fc103031e077c04f80ef0562036a054c029002a002426d8c670cce21e419086ab088a2202037c0c9001d00a640c801580a6041a004c003001e00e400a80a900de1b1c36980090052003c0298dd501bd02a602e800e8073014c011400380a602245e380110005003e0298089001e00e40088bc68073037402a80a9016e319c26d83f1007236940b640a989b6031c02a91f30142014c01183f507e2015c05482fb0162007401e80b500c600e40a940b1820e21e440c843b10ed02a61fa8053020e008c38e85a91f3e035407e80b901e6043470740a390f220640ad88708137015406c8697007a018a04cc03d022d025e00880dc8113001c06e4085801201960038b4680a7047406e4049800e2f1a01dc0a3014200ec04c809b019a02d43ce80e9074d010e0088b9a8073014c0039107240a031c2d4871d00720e9a013d1f323660282008c05b0022010c7538026808700ec72e4027836e041c02d8e97002240a40db812300aa0e6c032814105f647cc06384dd000e03540a9810d00860364142802709f24302013c36313fe377c21989fa8023016c0088e97000e009c883401180b640a40088af9020e012202dc1b700b5020601f8c1080c31024583835f1601016e008805b1612041c134805b82062f34204806115f2083c02d40618aca004202dc94f15f101360088af88093040c83886d51c3a1b6472185bd00ba096472982370092028a025c7d50331011607780e68087008c0868141240a028c8f9816d02a606240209107007a018c71880848083028c0b681d70142)) (q (ReplayFast.packedGroup 6 0x5401e8019001a045c06882b90002016c05a8003011a03a4072806501490036008800b000a007c006400180260044002801f0032005401e8da5002e155440782b300b6006c0528013000a003c00580090002004400a818b016202b401e806d01aa0bec0f681a5021a010472785f90cf61aca00dc0110026001400f8007002a00f46d28555056601b403c80190d7a06fa00ac007003e006c7428005003e006c01f8053003e004400a80070012000402580bb1f020d8400e401b8036008c0048001003e0082011c0490037000400390370daa1b5c3bf87090036008c6dd80728047003c00f804300fe00cc26180aa8037008c0038001001e007c81b86d71b7a006c2048edb141a32bc27f8c748047007c0008009000e010c01190370dae1c245cd80550165008e0008107011e001c000800f006e024c36b8dbd08123b6c506805f09fe04ea00ac145001700240058097016e002c00a8001012e00e200ac0150016025c03b8001000e002400a800b012e00a401880350db2390c01785cd1139002e0048001000e00bc00a800b006200a4066802300fa01140f08dc88047002400080070016033400a8021805201ac00dc0070086132402c8090802b000400480050036003c00a401b80220084002800900260004005803d027a00ac71e81d519ba032c03180af016e05a42f88051064d002e00580190ef6001a00cc001020d002e0008107000200e40008007012e213c05c8378800f003c0048007160d00260008022800f021404b80d3000a004c05e800701aa0024056800b101e02a2005c0050002002c0318019007a01a494b88bc8017004c002800101de2c4c04c82b7013e4a5c0514009812e01340048060800f004c0028007015a01d451f86ad101e290c041893f01de0adc21e80271479000600380050112033c023805700760bec0058001007e02040278067011500060038005008e033c01d800b010a001c002800b019e011c01d8b4f000e010c0028047019e00ec00584090036015c00083850e3e1d2491b8b008003001c02180050036011c067803b0016015c00088c71601002e002800b00ae033c17d8089005a0254012806700b900b6021800b0062006c04484b902160164827400b8086006c04484b9008e00b4005810b05ce016670180aa8017001401f806f000a010c01680370036015c04484b90f3a002c05f86e500e200140628057019e0bec04e843d0182029c30780c2805b001402b80cf05f60224016803f00b2021c03d80678f3a108405f809c805b010c00880050036022425c8047021602ac37286d301223fd4101820b005a019c910805a803b007408380a480ab132405540438262004a017c2370021008600391f28027001c0504011800a031a003c055000b004457c8103000e0012008c0050aca008a002c013005e004400d8043000a040c88980210dcd010e00d8011019213240428fc30e4a1ca438486cf00e203e48d2401b8086006a044c37101b9019603280dc805302244084007800e00a2034c0890135010e02180dc8007000c03480dc80af015c06e40d587360372028c08900a1034e00180ea819f05e406e403f800600fa066c0030112096a061c0031d25030600382a8817b000c50540bb800618b205cc003224d02de0448003149102d600180890c9d02ce00184748163176406e40ad8006022420940ab800e058a054c007113d029e00388a8814b001c43840a3800e28da04fc08901b1027600388a0812b000c09c408f800604ca046c003025d022e0018b7c810f000c0448d6a8103000c5bc407f800633b203ec003011235a203dc0890006359a03bc089176901d60038a3280e7000c6074071800e0592037c003182101ae0448c7e80cf0224683405d8006040202cc00301123582027c00316e10116044800319c100ce0018c728037037404481b71741004600d80dd0006022400881b71939004606e800300222e9a00dc00300362d3406e80030112375c0198ce102f21efa019c00301ba00cc6eb80051da601140bc8cec808b0374003804f234a1b2c38486cd1c86032408181df040a059c03582370b7a02941fa81310972059200dc00301ba01140088c8501ba03240228011003601360018b4c8037375c00d404581ba0224001803116d635840028dd7036e409c02e8ce1193a08dc75e8ead06b500be0018089002601140178d168093000c0448d16805f0374021802f0206002c36380868017000c06e86d30e4241c41c38203001615ca022c013008e0b140098047000e022412e8ba0801713dc0054013802600e4001810704d100e60448bfa8027013406e4007800e0372006c05523e603d402d400b8bbe429a003c00d00160324001800d0016004c0818039008a054405e8007082612e400d8823047a4a6c1288071103202ac11380c2808b00340058013007201241b88103008a000c8b38c0e80930dc4006800b0026040c01c8007008a459c047404580160dc4009800d02a22c24070808c8073001c00181510f1e104c05e80c910464a6c73d86d500433874043401b820602b40f3807a80270034081834d0091002e006815100aa0114005803b0045002e001804500aa02840988007001a054401085df07e60fd41cd84b905f6104c033800b2536004c00d8f5b09ee102401f8c11078e199434f812f2115006e00680392252) (ReplayFast.packedGroup 0 0x880090016004c00f8005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26649 : (runProg 6 (evenMask 217) (s26649,get4 s26649 0) p26649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h71 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u52 := (R (R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85) u116 116)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s26649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4640,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u116 116),Z5485,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2106 121),(R (R Z7259 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z191,(R (R Z4810 u8 8) u72 72),Z191,Z191⟩,⟨Z1348,Z6719,Z1348,Z1348⟩,⟨Z2356,(R (R Z7414 u21 21) u85 85),Z2356,Z2356⟩,(R u128 Z3246 128)⟩,⟨⟨Z675,Z4937,Z675,Z675⟩,⟨Z1531,(R (R Z6908 u10 10) u74 74),Z1531,Z1531⟩,⟨Z2573,(R (R Z7573 u21 21) u85 85),Z2573,Z2573⟩,Z3566⟩,⟨⟨(R Z827 u72 72),Z5127,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1712,Z7029,Z1712,Z1712⟩,⟨Z2783,Z7834,Z2783,Z2783⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1136,(R Z5610 u36 36),Z1136,Z1136⟩,⟨(R u44 Z2175 44),Z7304,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3052⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4851 u8 8) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1395 27),(R (R Z6766 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,Z7450,Z2404,Z2404⟩,(R u128 Z3303 128)⟩,⟨⟨Z712,Z4964,Z712,Z712⟩,⟨Z1552,Z6934,Z1552,Z1552⟩,⟨(R u52 Z2604 52),(R (R Z7599 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3633⟩,⟨⟨Z913,Z5323,Z913,Z913⟩,⟨Z1799,(R (R Z7192 u10 10) u74 74),Z1799,Z1799⟩,Z2824,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4760 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1184 71),(R Z5757 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2236 44),Z7334,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3155⟩,⟨⟨(R u91 Z557 91),(R (R Z4873 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2440 44),(R (R Z7496 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3339⟩,⟨⟨(R u71 Z759 71),(R Z5013 u36 36),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1591 91),Z6957,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2662 52),Z7646,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3691⟩,⟨⟨Z934,Z5385,Z934,Z934⟩,⟨(R u37 Z1879 37),(R (R Z7213 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2862,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4792 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1228,Z5799,Z1228,Z1228⟩,⟨(R u101 Z2311 101),Z7385,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z640,(R (R Z4895 u8 8) u72 72),Z640,Z640⟩,⟨Z1507,Z6845,Z1507,Z1507⟩,⟨(R u128 Z2481 128),Z7525,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3443⟩,⟨⟨Z800,Z5043,Z800,Z800⟩,⟨(R u128 Z1645 128),Z6982,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u101 Z2740 101),Z7735,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3756⟩,⟨⟨(R u52 Z1002 52),Z5431,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7235 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u128 Z2900 128),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4680,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z5491,Z1108,Z1108⟩,⟨(R u44 Z2128 44),(R (R Z7266 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6750 u10 10) u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2367,(R (R Z7420 u21 21) u85 85),Z2367,Z2367⟩,(R Z3263 u123 123)⟩,⟨⟨Z685,Z4945,Z685,Z685⟩,⟨Z1537,(R (R Z6914 u10 10) u74 74),Z1537,Z1537⟩,⟨Z2585,(R (R Z7579 u21 21) u85 85),Z2585,Z2585⟩,Z3575⟩,⟨⟨(R u65 Z859 65),Z5178,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),(R (R Z7176 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2790,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4745 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1140,Z5661,Z1140,Z1140⟩,⟨Z2214,Z7309,Z2214,Z2214⟩,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z4856 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1400 27),Z6791,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z7474,Z2421,Z2421⟩,(R u128 Z3307 128)⟩,⟨⟨(R Z719 u74 74),Z4984,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1560 27),Z6940,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7606 u21 21) u85 85),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3641⟩,⟨⟨Z921,(R Z5363 u36 36),Z921,Z921⟩,⟨(R Z1817 u103 103),(R (R Z7197 u10 10) u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2836,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u8 8) u72 72),Z88,Z88⟩,⟨Z1201,(R Z5771 u36 36),Z1201,Z1201⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7343,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u44 Z583 44),(R (R Z4879 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6813 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u44 Z2448 44),Z7502,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3353⟩,⟨⟨(R u71 Z765 71),Z5022,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1598 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 (R Z2671 u36 36) 52),Z7654,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3697⟩,⟨⟨(R u91 Z964 91),Z5392,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2869,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4796 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1234,Z5820,Z1234,Z1234⟩,⟨(R u101 Z2320 101),(R (R Z7398 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3201⟩,⟨⟨Z648,(R (R Z4901 u8 8) u72 72),Z648,Z648⟩,⟨Z1511,Z6871,Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z7540,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3472⟩,⟨⟨Z804,Z5051,Z804,Z804⟩,⟨Z1649,Z6993,Z1649,Z1649⟩,⟨Z2762,Z7756,Z2762,Z2762⟩,Z3795⟩,⟨⟨Z1016,Z5443,Z1016,Z1016⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7240 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u57 Z2915 57),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,(R Z5544 u36 36),Z1112,Z1112⟩,⟨(R Z2164 u108 108),(R (R Z7281 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4838 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z6754 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u102 102),Z7429,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z694 u10 10),Z4949,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1543,Z6920,Z1543,Z1543⟩,⟨(R Z2589 u116 116),(R (R Z7586 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3596⟩,⟨⟨Z894,Z5187,Z894,Z894⟩,⟨(R Z1759 u102 102),(R (R Z7182 u10 10) u74 74),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2800 u102 102),Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4749 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u85 85),Z5698,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7317,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z3136 121)⟩,⟨⟨Z512,(R (R (R Z4861 u8 8) u36 36) u72 72),Z512,Z512⟩,⟨(R u91 Z1422 91),Z6796,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2430 u103 103),Z7481,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u128 Z3311 128)⟩,⟨⟨Z724,Z4993,Z724,Z724⟩,⟨(R u27 Z1570 27),(R (R Z6946 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2648 52),(R (R Z7620 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3647⟩,⟨⟨Z926,(R Z5375 u36 36),Z926,Z926⟩,⟨Z1857,(R (R Z7203 u10 10) u74 74),Z1857,Z1857⟩,Z2847,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4784 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1216,(R Z5776 u36 36),Z1216,Z1216⟩,⟨(R u37 Z2285 37),Z7354,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3186 128)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4885 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6820,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u128 Z2464 128),Z7507,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3372⟩,⟨⟨Z777,Z5027,Z777,Z777⟩,⟨(R Z1628 u64 64),(R (R Z6968 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u37 Z2703 37),Z7673,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3742⟩,⟨⟨(R u91 Z973 91),Z5400,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R u52 Z2878 52),Z4112⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4802 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1248 u72 72),Z5829,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2335,Z7403,Z2335,Z2335⟩,Z3209⟩,⟨⟨(R Z665 u69 69),Z4910,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1515,Z6881,Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z7555,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3495⟩,⟨⟨Z810,Z5085,Z810,Z810⟩,⟨Z1653,Z7003,Z1653,Z1653⟩,⟨Z2771,Z7771,Z2771,Z2771⟩,Z3813⟩,⟨⟨Z1027,(R Z5464 u36 36),Z1027,Z1027⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7246 u10 10) u74 74),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2933 121),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4736 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,Z5596,Z1132,Z1132⟩,⟨(R Z2168 u74 74),(R (R Z7294 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4846 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1388 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z7438,Z2382,Z2382⟩,(R u128 Z3299 128)⟩,⟨⟨Z705,Z4959,Z705,Z705⟩,⟨Z1547,Z6929,Z1547,Z1547⟩,⟨(R Z2593 u116 116),(R (R Z7592 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3615⟩,⟨⟨Z905,Z5292,Z905,Z905⟩,⟨Z1765,(R (R Z7188 u10 10) u74 74),Z1765,Z1765⟩,(R Z2805 u102 102),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4756 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1173 u7 7),Z5736,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2229 44),(R (R Z7324 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4868 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z6803,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R (R Z7491 u21 21) u85 85),Z2435,Z2435⟩,(R u128 Z3315 128)⟩,⟨⟨Z753,Z5006,Z753,Z753⟩,⟨(R u91 Z1584 91),Z6951,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2654 52),Z7633,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3663⟩,⟨⟨Z930,(R Z5379 u36 36),Z930,Z930⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7207 u10 10) u74 74),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R Z2856 u103 103),(R (R Z4021 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4788 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1224 u8 8),Z5789,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2299,Z7364,Z2299,Z2299⟩,Z3193⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4889 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1503,Z6829,Z1503,Z1503⟩,⟨(R u128 Z2471 128),Z7513,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3378⟩,⟨⟨Z793,Z5032,Z793,Z793⟩,⟨(R u128 Z1641 128),Z6976,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u101 Z2729 101),Z7680,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3747⟩,⟨⟨(R u91 Z982 91),Z5408,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R (R Z7229 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u128 Z2893 128),Z4292⟩⟩,⟨⟨⟨Z187,(R (R Z4806 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1253 u72 72),Z5863,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2351 u38 38),Z7409,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4917,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1519,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1519,Z1519⟩,⟨(R u52 Z2553 52),(R (R Z7568 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3547⟩,⟨⟨Z819,(R Z5092 u36 36),Z819,Z819⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7022,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),Z7785,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3818⟩,⟨⟨(R Z1037 u116 116),Z5474,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2093 121),(R (R Z7252 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4652,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z5488,Z1095,Z1095⟩,⟨(R u121 Z2109 121),(R (R Z7260 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z192 u72 72),(R (R Z4811 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6726,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2358,(R (R Z7415 u21 21) u85 85),Z2358,Z2358⟩,(R u128 Z3247 128)⟩,⟨⟨Z679,(R Z4942 u36 36),Z679,Z679⟩,⟨Z1534,(R (R Z6909 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2574,(R (R Z7575 u21 21) u85 85),Z2574,Z2574⟩,Z3569⟩,⟨⟨(R Z828 u72 72),Z5136,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7034,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2784,Z7835,Z2784,Z2784⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4742 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z5636,Z1137,Z1137⟩,⟨(R u44 Z2179 44),Z7305,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u128 Z3091 128)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4853 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1396 27),Z6767,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,Z7451,Z2406,Z2406⟩,(R u128 Z3304 128)⟩,⟨⟨Z713,Z4970,Z713,Z713⟩,⟨(R u27 Z1554 27),Z6935,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2620 u59 59),(R (R Z7600 u21 21) u85 85),(R Z2620 u59 59),(R Z2620 u59 59)⟩,Z3635⟩,⟨⟨Z914,Z5348,Z914,Z914⟩,⟨(R Z1812 u103 103),(R (R Z7193 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2827,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4761 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1193 71),(R Z5758 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2239 44),Z7337,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3158⟩,⟨⟨(R u91 Z558 91),(R (R Z4874 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1446,(R (R Z6809 u21 21) u85 85),Z1446,Z1446⟩,⟨(R u44 Z2442 44),(R (R Z7498 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3341⟩,⟨⟨Z760,(R Z5018 u36 36),Z760,Z760⟩,⟨(R u91 Z1592 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2665 52),Z7647,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3692⟩,⟨⟨Z935,Z5386,Z935,Z935⟩,⟨(R u37 Z1880 37),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2863,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4793 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z5803,Z1229,Z1229⟩,⟨(R u101 Z2313 101),Z7386,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3198 128)⟩,⟨⟨Z642,(R (R Z4898 u8 8) u72 72),Z642,Z642⟩,⟨Z1508,Z6846,Z1508,Z1508⟩,⟨(R Z2483 u108 108),Z7526,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3456⟩,⟨⟨(R Z801 u8 8),Z5044,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1646,Z6983,Z1646,Z1646⟩,⟨(R Z2748 u85 85),Z7736,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3763⟩,⟨⟨(R u52 Z1005 52),Z5432,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7236 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2901,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4688,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1109,Z5494,Z1109,Z1109⟩,⟨(R u44 Z2129 44),(R (R Z7269 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z247,(R (R Z4831 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2368,(R (R Z7421 u21 21) u85 85),Z2368,Z2368⟩,(R u128 Z3291 128)⟩,⟨⟨Z686,Z4946,Z686,Z686⟩,⟨Z1538,(R (R Z6915 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2586,(R (R Z7582 u21 21) u85 85),Z2586,Z2586⟩,Z3579⟩,⟨⟨(R u65 Z866 65),Z5179,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1752,(R (R Z7177 u10 10) u74 74),Z1752,Z1752⟩,Z2792,Z3866⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4746 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1141,Z5674,Z1141,Z1141⟩,⟨(R (R Z2217 u108 108) u123 123),Z7312,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4857 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1402 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,Z7476,Z2424,Z2424⟩,(R u128 Z3308 128)⟩,⟨⟨(R Z720 u74 74),Z4985,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1564 27),Z6941,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7607 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3642⟩,⟨⟨Z922,Z5367,Z922,Z922⟩,⟨Z1845,(R (R Z7199 u10 10) u74 74),Z1845,Z1845⟩,Z2839,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4766 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1210,(R Z5773 u36 36),Z1210,Z1210⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7347,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z586 u10 10),(R (R Z4880 u8 8) u72 72),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6815 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2450,Z7503,Z2450,Z2450⟩,Z3355⟩,⟨⟨(R u71 Z768 71),Z5023,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1606,(R (R Z6963 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7655,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3727⟩,⟨⟨(R u91 Z967 91),Z5393,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u52 Z2871 52),Z4088⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4797 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1236,Z5824,Z1236,Z1236⟩,⟨(R u101 Z2322 101),Z7399,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3202⟩,⟨⟨Z656,Z4905,Z656,Z656⟩,⟨Z1512,Z6872,Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z7541,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3475⟩,⟨⟨Z806,Z5082,Z806,Z806⟩,⟨(R u128 Z1650 128),Z6995,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2764,Z7757,Z2764,Z2764⟩,Z3799⟩,⟨⟨Z1018,(R Z5444 u36 36),Z1018,Z1018⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7242 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4720,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,(R Z5545 u36 36),Z1113,Z1113⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7284 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1380 91),(R (R Z6755 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2379 u102 102),Z7431,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u128 Z3295 128)⟩,⟨⟨Z699,(R Z4956 u36 36),Z699,Z699⟩,⟨Z1544,Z6921,Z1544,Z1544⟩,⟨(R Z2590 u116 116),(R (R Z7588 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3602⟩,⟨⟨Z896,Z5199,Z896,Z896⟩,⟨(R Z1760 u102 102),(R (R Z7183 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2802 u102 102),Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4752 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u85 85),(R Z5708 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2224 44),(R (R Z7320 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z6797,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2432 u103 103),Z7486,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u128 Z3312 128)⟩,⟨⟨Z728,Z4995,Z728,Z728⟩,⟨(R u27 Z1571 27),Z6947,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2649 52),(R (R Z7621 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3649⟩,⟨⟨Z927,(R Z5376 u36 36),Z927,Z927⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z7204 u10 10) u74 74),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2850,(R (R Z4013 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4785 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1219,(R Z5779 u36 36),Z1219,Z1219⟩,⟨(R u37 Z2287 37),Z7356,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u128 Z3187 128)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4886 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1500,Z6823,Z1500,Z1500⟩,⟨Z2465,Z7509,Z2465,Z2465⟩,Z3373⟩,⟨⟨Z783,Z5028,Z783,Z783⟩,⟨(R Z1629 u64 64),(R (R Z6969 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u37 Z2706 37),Z7675,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3743⟩,⟨⟨(R u91 Z977 91),Z5403,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z2887 128),Z4256⟩⟩,⟨⟨⟨Z175,(R (R (R Z4803 u8 8) u36 36) u72 72),Z175,Z175⟩,⟨(R Z1250 u72 72),Z5853,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2345,Z7405,Z2345,Z2345⟩,Z3211⟩,⟨⟨(R Z666 u69 69),Z4912,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1516,(R (R Z6901 u10 10) u74 74),Z1516,Z1516⟩,⟨(R u121 Z2532 121),Z7558,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3539⟩,⟨⟨Z813,Z5089,Z813,Z813⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7004,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2774 u38 38),Z7774,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3814⟩,⟨⟨Z1029,(R Z5466 u36 36),Z1029,Z1029⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z7248 u10 10) u74 74),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2939 121),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4738 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,Z5601,Z1133,Z1133⟩,⟨(R (R Z2169 u74 74) u108 108),Z7296,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4847 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1390 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,Z7442,Z2385,Z2385⟩,(R u128 Z3300 128)⟩,⟨⟨Z706,Z4960,Z706,Z706⟩,⟨Z1548,Z6930,Z1548,Z1548⟩,⟨Z2594,(R (R Z7594 u21 21) u85 85),Z2594,Z2594⟩,Z3616⟩,⟨⟨Z906,Z5303,Z906,Z906⟩,⟨(R Z1786 u36 36),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2806,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4757 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5743,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 Z2230 44),(R (R Z7326 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4869 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z6804,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),(R (R Z7492 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u128 Z3316 128)⟩,⟨⟨Z754,Z5007,Z754,Z754⟩,⟨(R u91 Z1585 91),Z6953,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2656 52),Z7640,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3665⟩,⟨⟨Z931,Z5382,Z931,Z931⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7209 u10 10) u74 74),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2857 u103 103),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1225 u8 8),Z5790,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2304 101),Z7365,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3194⟩,⟨⟨Z618,(R (R Z4890 u8 8) u72 72),Z618,Z618⟩,⟨Z1504,Z6833,Z1504,Z1504⟩,⟨(R u128 Z2475 128),Z7516,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3380⟩,⟨⟨Z796,Z5033,Z796,Z796⟩,⟨(R u128 Z1642 128),Z6977,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u101 Z2732 101),Z7685,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3750⟩,⟨⟨Z985,Z5409,Z985,Z985⟩,⟨(R u37 Z1970 37),(R (R Z7230 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z2894 128),Z4296⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4807 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1329 u25 25),(R (R Z6714 u10 10) u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2353 u38 38),(R (R Z7411 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u128 Z3239 128)⟩,⟨⟨Z671,Z4918,Z671,Z671⟩,⟨Z1520,(R (R Z6905 u10 10) u74 74),Z1520,Z1520⟩,⟨(R u52 Z2554 52),(R (R Z7569 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3550⟩,⟨⟨Z822,Z5115,Z822,Z822⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7024,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2779 u38 38),Z7788,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3823⟩,⟨⟨(R Z1038 u116 116),Z5475,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2096 121),(R (R Z7254 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2946,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4664,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,Z5489,Z1106,Z1106⟩,⟨Z2112,(R (R Z7262 u10 10) u74 74),Z2112,Z2112⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z193 u72 72),(R (R Z4826 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1355 u89 89),Z6728,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2359,(R (R Z7417 u21 21) u85 85),Z2359,Z2359⟩,Z3251⟩,⟨⟨Z680,Z4943,Z680,Z680⟩,⟨Z1535,(R (R Z6911 u10 10) u74 74),Z1535,Z1535⟩,⟨Z2577,(R (R Z7576 u21 21) u85 85),Z2577,Z2577⟩,Z3570⟩,⟨⟨(R Z829 u72 72),Z5146,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7173 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2786,Z7840,Z2786,Z2786⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4743 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z5643,Z1138,Z1138⟩,⟨Z2188,(R (R Z7307 u21 21) u85 85),Z2188,Z2188⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4854 u8 8) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1398 27),Z6769,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2412,Z7456,Z2412,Z2412⟩,(R u128 Z3305 128)⟩,⟨⟨Z717,(R Z4981 u36 36),Z717,Z717⟩,⟨(R u27 Z1558 27),Z6936,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,(R (R Z7602 u21 21) u85 85),Z2632,Z2632⟩,Z3637⟩,⟨⟨Z916,Z5354,Z916,Z916⟩,⟨(R Z1813 u103 103),(R (R Z7194 u10 10) u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2829,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4762 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1194 71),(R Z5760 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2242 44),Z7338,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3175⟩,⟨⟨Z565,(R (R Z4876 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1470 u25 25),(R (R Z6810 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2444,(R (R Z7499 u21 21) u85 85),Z2444,Z2444⟩,Z3351⟩,⟨⟨(R u71 Z761 71),(R Z5019 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1596 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7649,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3694⟩,⟨⟨(R u27 Z941 27),Z5387,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u52 Z2865 52),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4794 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,Z5804,Z1231,Z1231⟩,⟨(R u101 Z2316 101),Z7389,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3199 128)⟩,⟨⟨Z645,(R (R Z4899 u8 8) u72 72),Z645,Z645⟩,⟨Z1509,Z6851,Z1509,Z1509⟩,⟨(R u57 Z2490 57),Z7533,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3470⟩,⟨⟨(R Z802 u8 8),Z5047,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u128 Z1647 128),Z6986,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2753,Z7743,Z2753,Z2753⟩,Z3786⟩,⟨⟨(R u52 Z1007 52),(R Z5433 u36 36),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7238 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u128 Z2905 128),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,Z5496,Z1110,Z1110⟩,⟨Z2148,(R (R Z7278 u10 10) u74 74),Z2148,Z2148⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4834 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1363 27),(R (R Z6752 u10 10) u74 74),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,Z7425,Z2374,Z2374⟩,(R u128 Z3292 128)⟩,⟨⟨Z687,Z4947,Z687,Z687⟩,⟨Z1539,Z6917,Z1539,Z1539⟩,⟨Z2587,(R (R Z7583 u21 21) u85 85),Z2587,Z2587⟩,Z3589⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5180,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1753,(R (R Z7178 u10 10) u74 74),Z1753,Z1753⟩,Z2794,Z3868⟩⟩,⟨⟨⟨Z35,(R (R Z4747 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1142 u85 85),Z5677,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7314,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),Z6794,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z7477,Z2427,Z2427⟩,(R u128 Z3309 128)⟩,⟨⟨(R Z722 u74 74),Z4986,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1565 27),Z6943,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7610 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3644⟩,⟨⟨Z924,Z5369,Z924,Z924⟩,⟨Z1848,(R (R Z7200 u10 10) u74 74),Z1848,Z1848⟩,Z2841,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,(R Z5774 u36 36),Z1212,Z1212⟩,⟨Z2276,Z7351,Z2276,Z2276⟩,(R Z3182 u64 64)⟩,⟨⟨Z596,(R (R Z4883 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1496 u89 89),(R (R Z6816 u21 21) u85 85),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u44 Z2453 44),Z7504,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3357⟩,⟨⟨(R u71 Z770 71),Z5024,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1620,(R (R Z6965 u21 21) u85 85),Z1620,Z1620⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7657,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3729⟩,⟨⟨(R u91 Z970 91),Z5394,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u52 Z2872 52),Z4092⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4800 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1238,Z5825,Z1238,Z1238⟩,⟨Z2325,Z7400,Z2325,Z2325⟩,Z3203⟩,⟨⟨Z657,Z4906,Z657,Z657⟩,⟨Z1513,Z6875,Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z7552,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3489⟩,⟨⟨Z807,Z5083,Z807,Z807⟩,⟨(R u128 Z1651 128),Z6996,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2766,Z7761,Z2766,Z2766⟩,Z3810⟩,⟨⟨Z1021,Z5452,Z1021,Z1021⟩,⟨Z2054,(R (R Z7243 u10 10) u74 74),Z2054,Z2054⟩,(R u121 Z2931 121),Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4733 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z5587,Z1114,Z1114⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7285 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z290,(R (R Z4842 u8 8) u72 72),Z290,Z290⟩,⟨(R u91 Z1381 91),(R (R Z6756 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2380 u102 102),Z7432,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u128 Z3296 128)⟩,⟨⟨Z700,Z4957,Z700,Z700⟩,⟨Z1545,Z6926,Z1545,Z1545⟩,⟨(R Z2591 u116 116),(R (R Z7589 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3613⟩,⟨⟨Z898,Z5201,Z898,Z898⟩,⟨(R Z1761 u102 102),(R (R Z7185 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2803 u102 102),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4753 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1146 u85 85),(R Z5710 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z7321 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z6800,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2433 u103 103),(R (R Z7489 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u128 Z3313 128)⟩,⟨⟨Z751,Z4998,Z751,Z751⟩,⟨(R u27 Z1572 27),Z6949,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2651 52),(R (R Z7624 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3651⟩,⟨⟨Z928,(R Z5377 u36 36),Z928,Z928⟩,⟨(R Z1866 u108 108),(R (R Z7205 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2853 u103 103),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4786 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1222 u8 8),(R Z5780 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2290 37),Z7357,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u128 Z3188 128)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4887 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1501,Z6824,Z1501,Z1501⟩,⟨(R u128 Z2469 128),Z7510,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3375⟩,⟨⟨Z789,Z5029,Z789,Z789⟩,⟨(R Z1630 u64 64),Z6972,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u37 Z2708 37),Z7676,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3745⟩,⟨⟨(R u91 Z979 91),Z5404,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),(R (R Z7227 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2888,Z4264⟩⟩,⟨⟨⟨Z181,(R (R Z4804 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1251 u72 72),Z5854,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2348,Z7406,Z2348,Z2348⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4913,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1517,(R (R Z6902 u10 10) u74 74),Z1517,Z1517⟩,⟨Z2537,Z7559,Z2537,Z2537⟩,Z3540⟩,⟨⟨Z815,Z5090,Z815,Z815⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7006,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2776 u38 38),Z7782,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3816⟩,⟨⟨Z1032,(R Z5471 u36 36),Z1032,Z1032⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z7249 u10 10) u74 74),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2940 121),(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4739 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z5606,Z1134,Z1134⟩,⟨Z2170,Z7297,Z2170,Z2170⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6762 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2392,Z7447,Z2392,Z2392⟩,(R u128 Z3301 128)⟩,⟨⟨Z707,Z4962,Z707,Z707⟩,⟨Z1549,Z6932,Z1549,Z1549⟩,⟨(R u52 Z2595 52),(R (R Z7595 u21 21) u85 85),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3620⟩,⟨⟨Z909,Z5320,Z909,Z909⟩,⟨(R Z1787 u36 36),(R (R Z7190 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2808,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1180 71),(R Z5753 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2233 44),(R (R Z7327 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4870 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,(R (R Z7493 u21 21) u85 85),Z2437,Z2437⟩,Z3322⟩,⟨⟨(R u71 Z755 71),Z5008,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1586 91),Z6954,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2658 52),Z7643,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3689⟩,⟨⟨Z932,Z5383,Z932,Z932⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z7210 u10 10) u74 74),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2859,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4790 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1226 u8 8),Z5791,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2307 101),Z7367,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3195 128)⟩,⟨⟨Z621,(R (R Z4891 u8 8) u72 72),Z621,Z621⟩,⟨Z1505,Z6842,Z1505,Z1505⟩,⟨Z2476,Z7519,Z2476,Z2476⟩,Z3434⟩,⟨⟨(R Z798 u8 8),Z5039,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1643,Z6979,Z1643,Z1643⟩,⟨(R u101 Z2734 101),Z7691,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3752⟩,⟨⟨Z989,Z5412,Z989,Z989⟩,⟨(R u37 Z1972 37),(R (R Z7232 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2895,Z4300⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4808 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6716,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2354 u38 38),(R (R Z7412 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u128 Z3240 128)⟩,⟨⟨Z673,Z4919,Z673,Z673⟩,⟨Z1524,(R (R Z6906 u10 10) u74 74),Z1524,Z1524⟩,⟨(R u52 Z2557 52),(R (R Z7570 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3563⟩,⟨⟨(R Z824 u72 72),Z5116,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7025,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2780,Z7789,Z2780,Z2780⟩,Z3824⟩,⟨⟨(R Z1039 u116 116),Z5478,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2100 121),(R (R Z7255 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2947 57),Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4676,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,Z5490,Z1107,Z1107⟩,⟨Z2117,(R (R Z7263 u10 10) u74 74),Z2117,Z2117⟩,(R u57 Z2955 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4827 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6748 u10 10) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2362,(R (R Z7418 u21 21) u85 85),Z2362,Z2362⟩,Z3257⟩,⟨⟨Z681,Z4944,Z681,Z681⟩,⟨Z1536,(R (R Z6912 u10 10) u74 74),Z1536,Z1536⟩,⟨Z2584,(R (R Z7578 u21 21) u85 85),Z2584,Z2584⟩,Z3572⟩,⟨⟨(R u1 Z833 1),Z5160,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2788,Z7846,Z2788,Z2788⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4744 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,Z5656,Z1139,Z1139⟩,⟨Z2207,Z7308,Z2207,Z2207⟩,Z3105⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4855 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u27 Z1399 27),Z6776,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z7458,Z2415,Z2415⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z718 u74 74),Z4982,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1559 27),Z6937,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,(R (R Z7603 u21 21) u85 85),Z2639,Z2639⟩,Z3639⟩,⟨⟨Z920,Z5359,Z920,Z920⟩,⟨(R Z1814 u103 103),(R (R Z7196 u10 10) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2834,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4764 u8 8) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1196 u85 85),(R Z5770 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7341,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3178⟩,⟨⟨Z582,(R (R Z4878 u8 8) u72 72),Z582,Z582⟩,⟨Z1489,(R (R Z6812 u21 21) u85 85),Z1489,Z1489⟩,⟨(R u44 Z2446 44),Z7501,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3352⟩,⟨⟨(R u71 Z764 71),Z5021,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1597 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7650,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3696⟩,⟨⟨(R u27 Z945 27),Z5390,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2866 52),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4795 u8 8) u72 72),Z141,Z141⟩,⟨Z1232,Z5818,Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z7395,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3200 128)⟩,⟨⟨Z647,(R (R Z4900 u8 8) u72 72),Z647,Z647⟩,⟨Z1510,Z6854,Z1510,Z1510⟩,⟨(R u57 Z2499 57),Z7534,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3471⟩,⟨⟨(R Z803 u8 8),Z5048,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u128 Z1648 128),Z6992,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2758,Z7754,Z2758,Z2758⟩,Z3794⟩,⟨⟨(R u52 Z1008 52),Z5441,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7239 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2908 u116 116),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,Z5499,Z1111,Z1111⟩,⟨Z2160,(R (R Z7280 u10 10) u74 74),Z2160,Z2160⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4836 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6753 u10 10) u74 74),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2376 u102 102),Z7428,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3293 128)⟩,⟨⟨Z691,Z4948,Z691,Z691⟩,⟨Z1540,(R (R Z6919 u21 21) u85 85),Z1540,Z1540⟩,⟨(R Z2588 u116 116),(R (R Z7585 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3591⟩,⟨⟨Z883,Z5184,Z883,Z883⟩,⟨Z1754,(R (R Z7179 u10 10) u74 74),Z1754,Z1754⟩,Z2797,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4748 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u85 85),Z5691,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7315,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1421 91),Z6795,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2429 u103 103),Z7480,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z723 u74 74),Z4987,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1566 27),Z6944,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7618 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3645⟩,⟨⟨Z925,(R Z5373 u36 36),Z925,Z925⟩,⟨Z1851,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z1851,Z1851⟩,Z2845,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4781 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1214,(R Z5775 u36 36),Z1214,Z1214⟩,⟨(R u37 Z2278 37),Z7353,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3184 u64 64)⟩,⟨⟨Z608,(R (R Z4884 u8 8) u72 72),Z608,Z608⟩,⟨(R (R Z1498 u85 85) u89 89),Z6819,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2463,Z7506,Z2463,Z2463⟩,Z3359⟩,⟨⟨Z773,Z5026,Z773,Z773⟩,⟨Z1627,(R (R Z6966 u21 21) u85 85),Z1627,Z1627⟩,⟨Z2700,Z7658,Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u91 Z971 91),Z5399,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2875,Z4096⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4801 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1240,Z5828,Z1240,Z1240⟩,⟨Z2329,Z7401,Z2329,Z2329⟩,Z3204⟩,⟨⟨Z660,Z4909,Z660,Z660⟩,⟨Z1514,Z6876,Z1514,Z1514⟩,⟨(R u121 Z2525 121),Z7554,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3491⟩,⟨⟨Z809,Z5084,Z809,Z809⟩,⟨(R u128 Z1652 128),Z6999,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2768,Z7766,Z2768,Z2768⟩,Z3811⟩,⟨⟨Z1026,Z5462,Z1026,Z1026⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z7245 u10 10) u74 74),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2932 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4735 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,Z5591,Z1115,Z1115⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7290 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4845 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2381 u102 102),Z7434,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u128 Z3297 128)⟩,⟨⟨Z701,Z4958,Z701,Z701⟩,⟨Z1546,Z6927,Z1546,Z1546⟩,⟨Z2592,(R (R Z7591 u21 21) u85 85),Z2592,Z2592⟩,Z3614⟩,⟨⟨Z901,Z5282,Z901,Z901⟩,⟨(R Z1763 u102 102),(R (R Z7186 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2804 u102 102),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4755 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5719,Z1148,Z1148⟩,⟨(R u44 Z2227 44),(R (R Z7323 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z6801,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2434 u103 103),(R (R Z7490 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u71 Z752 71),Z5005,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1580 91),Z6950,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2652 52),(R (R Z7625 u21 21) u85 85),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3661⟩,⟨⟨Z929,(R Z5378 u36 36),Z929,Z929⟩,⟨(R Z1867 u116 116),(R (R Z7206 u10 10) u74 74),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2855 u103 103),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4787 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1223,(R Z5783 u36 36),Z1223,Z1223⟩,⟨(R u37 Z2291 37),Z7359,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3192⟩,⟨⟨(R Z616 u108 108),(R (R Z4888 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1502,Z6827,Z1502,Z1502⟩,⟨Z2470,Z7512,Z2470,Z2470⟩,Z3376⟩,⟨⟨Z790,Z5031,Z790,Z790⟩,⟨(R Z1632 u64 64),Z6973,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u37 Z2714 37),Z7679,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3746⟩,⟨⟨(R u91 Z980 91),Z5405,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),(R (R Z7228 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2889,Z4288⟩⟩,⟨⟨⟨Z183,(R (R Z4805 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1252 u72 72),Z5857,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2350 u38 38),Z7408,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4916,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1518,(R (R Z6903 u10 10) u74 74),Z1518,Z1518⟩,⟨Z2541,(R (R Z7567 u21 21) u85 85),Z2541,Z2541⟩,Z3546⟩,⟨⟨Z816,Z5091,Z816,Z816⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7007,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2777 u38 38),Z7784,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3817⟩,⟨⟨Z1036,Z5473,Z1036,Z1036⟩,⟨Z2086,(R (R Z7251 u10 10) u74 74),Z2086,Z2086⟩,(R u121 Z2942 121),(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4740 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z5608 u36 36),Z1135,Z1135⟩,⟨(R u44 Z2172 44),Z7301,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z2998⟩,⟨⟨(R u71 Z343 71),(R (R Z4850 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1394,Z6765,Z1394,Z1394⟩,⟨Z2403,Z7448,Z2403,Z2403⟩,(R u128 Z3302 128)⟩,⟨⟨Z711,Z4963,Z711,Z711⟩,⟨Z1550,(R (R Z6933 u21 21) u85 85),Z1550,Z1550⟩,⟨(R u52 Z2600 52),(R (R Z7597 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3632⟩,⟨⟨Z910,Z5321,Z910,Z910⟩,⟨(R Z1788 u36 36),(R (R Z7191 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2811,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4759 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1182 71),(R Z5754 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2235 44),(R (R Z7330 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4872 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,(R (R Z7495 u21 21) u85 85),Z2439,Z2439⟩,Z3326⟩,⟨⟨(R u71 Z758 71),(R Z5012 u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1590 91),Z6956,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2660 52),Z7644,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3690⟩,⟨⟨Z933,Z5384,Z933,Z933⟩,⟨(R u37 Z1878 37),(R (R Z7212 u10 10) u74 74),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u52 Z2860 52),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4791 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1227 u8 8),Z5793,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2310 101),Z7374,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3196 128)⟩,⟨⟨Z634,(R (R Z4894 u8 8) u72 72),Z634,Z634⟩,⟨Z1506,Z6843,Z1506,Z1506⟩,⟨(R u128 Z2477 128),Z7523,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3441⟩,⟨⟨(R Z799 u8 8),Z5042,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1644,Z6980,Z1644,Z1644⟩,⟨(R u101 Z2738 101),Z7721,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3754⟩,⟨⟨Z1001,Z5414,Z1001,Z1001⟩,⟨Z2011,(R (R Z7233 u10 10) u74 74),Z2011,Z2011⟩,(R u128 Z2899 128),Z4320⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4809 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1344,Z6717,Z1344,Z1344⟩,⟨(R Z2355 u38 38),(R (R Z7413 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3245 128)⟩,⟨⟨Z674,Z4931,Z674,Z674⟩,⟨Z1526,(R (R Z6907 u10 10) u74 74),Z1526,Z1526⟩,⟨Z2560,(R (R Z7572 u21 21) u85 85),Z2560,Z2560⟩,Z3564⟩,⟨⟨Z826,Z5125,Z826,Z826⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7028,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2781,Z7810,Z2781,Z2781⟩,Z3830⟩,⟨⟨(R Z1040 u116 116),Z5482,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2102 121),(R (R Z7257 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2950 57),Z4624⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26649 ok26649)
