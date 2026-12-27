import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 9372062987713613070400) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443416725) (lf 8781316788803793485836) (lf 16443416725) (lf 16443416725)) (lf 2007267)) (node (node (lf 97317584773261) (lf 136350985748600) (lf 97317584773261) (lf 97317584773261)) (node (lf 9002857885867424759956) (lf 936847138179645452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232471708) (lf 936833390257455130) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768221)) (node (node (lf 981871590655615122) (lf 8265006119719660945432) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021037) (lf 1062963868517138483) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772442787) (lf 999913472794427434) (lf 15772442787) (lf 15772442787)) (lf 141304224686273)) (node (node (lf 123705863954589) (lf 1080958479173025822) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 103364830920736) (lf 581699) (lf 581699)) (lf 139104396091621) (lf 3178813))) (node (node (node (lf 1335443) (lf 139647641436227) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 9372081032898448162936) (lf 11879702695) (lf 11879702695)) (node (lf 8120885273) (lf 9445579719443640451084) (lf 8120885273) (lf 8120885273)) (lf 8389566517)) (node (node (lf 46732801155093) (lf 1080969473349779520) (lf 46732801155093) (lf 46732801155093)) (node (lf 1368215) (lf 806232304564568090) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 9445723842328297963546) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445872513900345000124)) (node (node (lf 121506840682645) (lf 1008893188419354654) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592303) (lf 1153042459476811868) (lf 4362592303) (lf 4362592303)) (node (lf 2007269) (lf 8191246184813662093372) (lf 2007269) (lf 2007269)) (lf 3326211)) (node (node (lf 1335331) (lf 1135009372222488634) (lf 1335331) (lf 1335331)) (node (lf 126458200121478) (lf 130852890460196) (lf 126458200121478) (lf 126458200121478)) (lf 132507192090855) (lf 3178833))) (node (node (node (lf 13355901063) (lf 1080987063388209219) (lf 13355901063) (lf 13355901063)) (node (lf 97318524526737) (lf 12617932860) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241869851) (lf 7674539170375017906196) (lf 6241869851) (lf 6241869851)) (lf 2023655)) (node (node (lf 7822230220957885309060) (lf 1144046256412147824) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 1153057305031344160) (lf 16711622837) (lf 16711622837)) (node (lf 6510321745) (lf 8191246169420499304480) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106334)) (node (node (lf 34636831121435) (lf 139649520730238) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819226783) (lf 122055186694156) (lf 12819226783) (lf 12819226783)) (node (lf 16712081637) (lf 8707863110767084290118) (lf 16712081637) (lf 16712081637)) (lf 3293467)) (node (node (lf 8412526037914533249156) (lf 1135024765385277526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989319) (lf 129754184122416) (lf 6375989319) (lf 6375989319)) (lf 70926084202545) (lf 3277151))) (node (node (node (lf 94568470126724) (lf 1143997877900525592) (lf 94568470126724) (lf 94568470126724)) (node (lf 434227) (lf 15838666860) (lf 434227) (lf 434227)) (node (lf 1567320846489067610) (lf 8781541973183208931348) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17114816747)) (node (node (lf 88520954929301) (lf 8855148807692109463576) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004373065261234) (lf 140749501890602) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474257) (lf 8781713116566119088160) (lf 141302345474257) (lf 141302345474257)) (lf 70926889590897)) (node (node (lf 14966579355) (lf 1026926278626541632) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 140747421515796) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846266603) (lf 8707863122861712195676) (lf 16846266603) (lf 16846266603)) (lf 3260715)) (node (node (lf 101716705222821) (lf 9298023806540972556346) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698586323) (lf 120960238452816) (lf 14698586323) (lf 14698586323)) (lf 132507191877809) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 1062952877965025444) (lf 9150666042126304673878) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609976631495) (lf 7305631306099873546252) (lf 122609976631495) (lf 122609976631495)) (lf 2023603)) (node (node (lf 1204243) (lf 1144009972528431150) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 999897532962947084) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364353055) (lf 8191246166121964421146) (lf 69825364353055) (lf 69825364353055)) (lf 139105067049149)) (node (node (lf 88521223397525) (lf 8855392002071987912728) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557073053) (lf 1071971072536854608) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 999920069864292394) (lf 64328745918501) (lf 64328745918501)) (lf 141303419248833)) (node (node (lf 106113677893777) (lf 8855446054063609479208) (lf 106113677893777) (lf 106113677893777)) (node (lf 1736836) (lf 122056528871456) (lf 1736836) (lf 1736836)) (lf 1135039063399416036) (lf 3350935))) (node (node (node (lf 2483134469) (lf 1080947480969371672) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 9932529684) (lf 16040452263) (lf 16040452263)) (node (lf 991317) (lf 8781541968785162420236) (lf 991317) (lf 991317)) (lf 16712114357)) (node (node (lf 10182981059645083369476) (lf 1080980468466057300) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 1062947928685772826) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088606) (lf 891800691847544864) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 2089087)) (node (node (lf 103914386137229) (lf 864783497901375528) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 1071986461673111660) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 8781641074365243818044) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 11208532131) (lf 1035933478955040832) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 13288128554) (lf 745551) (lf 745551)) (lf 140203907735727) (lf 3277139))) (node (node (node (lf 352267) (lf 1144046255204073539) (lf 352267) (lf 352267)) (node (lf 132504104607919) (lf 16577511494) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853203) (lf 8707583860102396117012) (lf 14832853203) (lf 14832853203)) (lf 17249018041)) (node (node (lf 10671562903) (lf 711654513232298008) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 990890335318802468) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 8117504229121800667168) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 10551960982613844549654) (lf 837768497206870068) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1581121) (lf 84672327663636) (lf 1581121) (lf 1581121)) (node (lf 131956832239784) (lf 9445795924111591833670) (lf 131956832239784) (lf 131956832239784)) (lf 3522847)) (node (node (lf 6912548903) (lf 1144037462198173792) (lf 6912548903) (lf 6912548903)) (node (lf 7583965263) (lf 114361826410556) (lf 7583965263) (lf 7583965263)) (lf 62129722499121) (lf 3391845))) (node (node (node (lf 11745353863) (lf 117658214334550) (lf 11745353863) (lf 11745353863)) (node (lf 1466531) (lf 15972884590) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 8707800032884510294036) (lf 123709890977949) (lf 123709890977949)) (lf 16846119099)) (node (node (lf 101165338640532) (lf 837764098891923480) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 1112510066856788028) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 7674737337554715590692) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926621089889)) (node (node (lf 1318945) (lf 1135012669683630144) (lf 1318945) (lf 1318945)) (node (lf 141300197728433) (lf 96767358402586) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 9445804943405474496604) (lf 1941613) (lf 1941613)) (lf 3440943)) (node (node (lf 10994520702000933650442) (lf 9150539929242110165056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981902380739747986) (lf 140751448047696) (lf 981902380739747986) (lf 981902380739747986)) (lf 141303419347153) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 8707709976289488437388) (lf 9298240000213807661152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108003719927611542) (lf 7674584201973245181964) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1859763)) (node (node (lf 1812127763) (lf 1008908580776837178) (lf 1812127763) (lf 1812127763)) (node (lf 1515671) (lf 806232304161914900) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 8117504225823265783834) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224653501)) (node (node (lf 86322065875085) (lf 8855446045267516456984) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 1153035862407045200) (lf 139100905971869) (lf 139100905971869)) (node (lf 1603345246266892324) (lf 1071986461069115434) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 9482770506746634698944)) (node (node (lf 123705863905425) (lf 837768498280611892) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 11006197796) (lf 1630279) (lf 1630279)) (lf 1135039063399366828) (lf 3211591))) (node (node (node (lf 1155205) (lf 131951865233475) (lf 1155205) (lf 1155205)) (node (lf 35737416622121) (lf 12013797408) (lf 35737416622121) (lf 35737416622121)) (node (lf 794649) (lf 8707800028486463782924) (lf 794649) (lf 794649)) (lf 16443547861)) (node (node (lf 117110136283283) (lf 1144031962760986710) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639541) (lf 846775146974248992) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 1153009474127347744) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711704186634616894)) (node (node (lf 6936696433977169445004) (lf 102266125385786) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8523341855) (lf 87970325725196) (lf 8523341855) (lf 8523341855)) (node (lf 16040911075) (lf 8191291226307494019142) (lf 16040911075) (lf 16040911075)) (lf 3195157)) (node (node (lf 55528894308389) (lf 1144019870012129344) (lf 55528894308389) (lf 55528894308389)) (node (lf 876611) (lf 15838576682) (lf 876611) (lf 876611)) (lf 1080995317913796782) (lf 3178845))) (node (node (node (lf 17985282058) (lf 783709907710230552) (lf 17985282058) (lf 17985282058)) (node (lf 132503030833321) (lf 16577593424) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846151899) (lf 8707601874500905631764) (lf 16846151899) (lf 16846151899)) (lf 8389615707)) (node (node (lf 14429642899) (lf 954848893110747160) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 103366105989162) (lf 33539064422427) (lf 33539064422427)) (node (lf 8657838113) (lf 9445669802431304302624) (lf 8657838113) (lf 8657838113)) (lf 70927023841377)) (node (node (lf 105014166282395) (lf 1135006072613863476) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567457) (lf 96766955749396) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 8781641085360360095824) (lf 7449976939) (lf 7449976939)) (lf 3326241)) (node (node (lf 15503515811) (lf 1144050656337707128) (lf 15503515811) (lf 15503515811)) (node (lf 16107962577) (lf 130854501072956) (lf 16107962577) (lf 16107962577)) (lf 141303419363565) (lf 3178861))) (node (node (node (lf 11678236816) (lf 864783497096069160) (lf 11678236816) (lf 11678236816)) (node (lf 93091568025198314593337380) (lf 806225706555179020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218709) (lf 8781650059574266019860) (lf 139103322218709) (lf 139103322218709)) (lf 70926889558125)) (node (node (lf 10404224882845061103626) (lf 1008900884732313624) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 68723839311925) (lf 1112511167039520838) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564843680) (lf 8707800041680603316260) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 116061638510497148659695680)) (node (node (lf 53330676293657) (lf 1117015863360159840) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 120956614574106) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788193594314408036) (lf 9445804952201567518828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375413)) (node (node (lf 90068884532267569981440010) (lf 9150593972437638709312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7852499029) (lf 140752253354076) (lf 7852499029) (lf 7852499029)) (lf 17248952497) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 11543904323) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 9372081019704308629600) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839167513) (lf 7305757406889440149516) (lf 5839167513) (lf 5839167513)) (lf 8389599349)) (node (node (lf 10403111059) (lf 1135009370343440442) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 891811142442729492) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 9445669799132769419290) (lf 123710025162911) (lf 123710025162911)) (lf 139104664395965)) (node (node (lf 121506572230797) (lf 9298239960631389061144) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697948) (lf 1071977669606621276) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 8117504237917893689392) (lf 15369789605) (lf 15369789605)) (lf 3227907)) (node (node (lf 8265006124671624773784) (lf 1135006073687605300) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217821735768159698950) (lf 114360215797796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110621361578709332567834702) (lf 3244363))) (node (node (node (lf 1105927) (lf 138550008840259) (lf 1105927) (lf 1105927)) (node (lf 1369155862660497448) (lf 11811577904) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1794139) (lf 8781641047976964751372) (lf 1794139) (lf 1794139)) (lf 1040503)) (node (node (lf 7822122132367603810436) (lf 1135030261064368224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 990890335050367008) (lf 8120639529) (lf 8120639529)) (node (lf 6510338081) (lf 8781496943784004911136) (lf 6510338081) (lf 6510338081)) (lf 141304358887647)) (node (node (lf 8117414155484147122316) (lf 123156846313568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 103363488743436) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 8191345269503022563398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326229)) (node (node (lf 99517413531813) (lf 1117009267364134996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1917146) (lf 108863462883376) (lf 1917146) (lf 1917146)) (lf 70926084202605) (lf 3293533))) (node (node (node (lf 774704907479523460) (lf 963853892805378072) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8855301943827497320592) (lf 14899634270) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9224371956933029675162) (lf 7305757411287486660628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 1253401) (lf 1116978479696379928) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 120958292295722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 9445723845626832846880) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808577)) (node (node (lf 14966595743) (lf 1080966175620202554) (lf 14966595743) (lf 14966595743)) (node (lf 96718788228421268288241712) (lf 120956211920916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960491) (lf 9445732879214366670928) (lf 7449960491) (lf 7449960491)) (lf 3408169)) (node (node (lf 26940786663461) (lf 8855446057362144362542) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 122059079008326) (lf 6107603027) (lf 6107603027)) (lf 16175194321) (lf 3309933))) (node (node (node (lf 14026940557) (lf 116559776448596) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 135799081615372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232520916) (lf 8707583863400931000346) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 68727329366109)) (node (node (lf 87421711769747) (lf 1144008873553674264) (lf 87421711769747) (lf 87421711769747)) (node (lf 1423205656265465908) (lf 1112519963132674118) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 15772459235) (lf 990900775847247914) (lf 15772459235) (lf 15772459235)) (lf 141304359002305)) (node (node (lf 1297089473536073758) (lf 1117024659453182064) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9445602264933595545760) (lf 140747824168986) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1639378441600868452) (lf 3408183)) (node (node (lf 103915728511117) (lf 9150666030031676768320) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916693) (lf 130857722298476) (lf 14295916693) (lf 14295916693)) (lf 958563) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 9372081002112122585152) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 7674539165976971395084) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007251)) (node (node (lf 114909770817677) (lf 138550009004156) (lf 114909770817677) (lf 114909770817677)) (node (lf 9002839869819446395028) (lf 936825696293617676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 7674638252865355120666) (lf 1826911) (lf 1826911)) (lf 141304224768189)) (node (node (lf 981886983952629915) (lf 8855301930079440338968) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021021) (lf 1062963873282097232) (lf 139100906021021) (lf 139100906021021)) (node (lf 1053968771944571042) (lf 1062963868517138474) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224555201)) (node (node (lf 106113677910161) (lf 9371954882630858309662) (lf 106113677910161) (lf 106113677910161)) (node (lf 680003) (lf 108862389141536) (lf 680003) (lf 680003)) (lf 132507057823917) (lf 3195197))) (node (node (node (lf 89070240841860) (lf 954846689523949592) (lf 89070240841860) (lf 89070240841860)) (node (lf 12819243183) (lf 108863664611398) (lf 12819243183) (lf 12819243183)) (node (lf 794709) (lf 7674737324360576057356) (lf 794709) (lf 794709)) (lf 16980582645)) (node (node (lf 10182836929063844724740) (lf 1116998270368809024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2023591) (lf 891811142845382682) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 8707863086577828479002) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445872513899808129212)) (node (node (lf 103914654638221) (lf 1080950782457413662) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 1071978769118249054) (lf 4362592287) (lf 4362592287)) (node (lf 1876133) (lf 8707755018878469062716) (lf 1876133) (lf 1876133)) (lf 3383707)) (node (node (lf 2885984291) (lf 963875884916981824) (lf 2885984291) (lf 2885984291)) (node (lf 663623) (lf 140748495257636) (lf 663623) (lf 663623)) (lf 140203907735787) (lf 3211601))) (node (node (node (lf 13356032135) (lf 1135030259721961539) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 13288128563) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087579) (lf 6051252713483388846100) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 1237015) (lf 1135043455203901560) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 846775147242684452) (lf 12953526441) (lf 12953526441)) (node (lf 8657838173) (lf 8707755003485306273824) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106302)) (node (node (lf 52229017165851) (lf 864786796436258862) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325167) (lf 129751768203276) (lf 17114325167) (lf 17114325167)) (node (lf 16711983273) (lf 8781650087062056714310) (lf 16711983273) (lf 16711983273)) (lf 3326235)) (node (node (lf 8412526040113556504708) (lf 1080987067414872160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 130853695766576) (lf 7449731143) (lf 7449731143)) (lf 62129856716849) (lf 3318163))) (node (node (node (lf 10671497351) (lf 11544002704) (lf 10671497351) (lf 10671497351)) (node (lf 483379) (lf 16577822828) (lf 483379) (lf 483379)) (node (lf 1567320846287716436) (lf 9445624759837960749076) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 17114816731)) (node (node (lf 101715631349909) (lf 774711505085333528) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150620029082) (lf 891816092325429308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890896033) (lf 9445795903220870905888) (lf 123709890896033) (lf 123709890896033)) (lf 70926889590849)) (node (node (lf 14966579351) (lf 1035933477881299008) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 87971265249306) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 8781650099156684619868) (lf 16040943843) (lf 16040943843)) (lf 3309867)) (node (node (lf 11879653541) (lf 9371954898024021098554) (lf 11879653541) (lf 11879653541)) (node (lf 14295916691) (lf 122059750096976) (lf 14295916691) (lf 14295916691)) (lf 17248952557) (lf 3309935)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 1062946280693858444) (lf 9372026971011221946454) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 7674566187574735667212) (lf 122609976533143) (lf 122609976533143)) (lf 2056403)) (node (node (lf 1543675923) (lf 837768496401563700) (lf 1543675923) (lf 1543675923)) (node (lf 1515699) (lf 1071955127001006092) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 8707755000186771390490) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719069)) (node (node (lf 88521223397517) (lf 8265105198911463276568) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472877) (lf 1112519963803762768) (lf 139101174472877) (lf 139101174472877)) (node (lf 1603345246266892386) (lf 1062970465587003434) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 9482770506747171700960)) (node (node (lf 123705863938193) (lf 9371954888128416448552) (lf 123705863938193) (lf 123705863938193)) (node (lf 1867908) (lf 129753110380576) (lf 1867908) (lf 1867908)) (lf 1080994218402152620) (lf 3375425))) (node (node (node (lf 2483200005) (lf 92369446264872) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 12013699092) (lf 16040583343) (lf 16040583343)) (node (lf 696345) (lf 9445624755439914237964) (lf 696345) (lf 696345)) (lf 16980549861)) (node (node (lf 10182981059645284720644) (lf 1117009265485086804) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543157) (lf 1071955127940530202) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 936836688792338464) (lf 1843297) (lf 1843297)) (lf 70927023726687)) (node (node (lf 121506572181645) (lf 1008898685977493544) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 1153052358504087662) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8781713131959281877052) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 15235063971) (lf 1080969475228827712) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 13959299114) (lf 876623) (lf 876623)) (lf 140203773485287) (lf 3227993))) (node (node (node (lf 1155085) (lf 85772108693528) (lf 1155085) (lf 1155085)) (node (lf 132503030849681) (lf 13959299123) (lf 132503030849681) (lf 132503030849681)) (node (lf 16846135515) (lf 8781370836397368541204) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284664)) (node (node (lf 10268893319) (lf 94568470216728) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 999897534573559844) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 8191291205416773091360) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 10551960982613777399830) (lf 864790094971142196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 87970862596116) (lf 35738356260913) (lf 35738356260913)) (node (lf 136355549855912) (lf 9445804931310846591046) (lf 136355549855912) (lf 136355549855912)) (lf 3178785)) (node (node (lf 11745435815) (lf 1117024660526923888) (lf 11745435815) (lf 11745435815)) (node (lf 62128917192783) (lf 120958896275516) (lf 62128917192783) (lf 62128917192783)) (lf 70926083956785) (lf 3457381))) (node (node (node (lf 95668115996806) (lf 123155772473440) (lf 95668115996806) (lf 95668115996806)) (node (lf 1466515) (lf 16577839214) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 8781587009179482718228) (lf 139103053766869) (lf 139103053766869)) (lf 2072701)) (node (node (lf 101165808427158) (lf 864785696656195608) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026805) (lf 1071960077420576828) (lf 35738222026805) (lf 35738222026805)) (node (lf 1013431976714698912) (lf 8191246171619522560036) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926621089857)) (node (node (lf 35736342749209) (lf 1008923974744932438) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197728417) (lf 103364428267546) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722712165) (lf 8781713150650979549278) (lf 62129722712165) (lf 62129722712165)) (lf 3178801)) (node (node (lf 10994736874783047434250) (lf 8265105220901695832128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 122060555403356) (lf 1744981) (lf 1744981)) (lf 141303419347121) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 9372026976508780085344) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 891789696731267084) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1728691)) (node (node (lf 10134659219) (lf 1026922979286351930) (lf 10134659219) (lf 10134659219)) (node (lf 2023609) (lf 806234503185203220) (lf 2023609) (lf 2023609)) (node (lf 123710025195735) (lf 8191291202118238208026) (lf 123710025195735) (lf 123710025195735)) (lf 141304224522429)) (node (node (lf 103914386186389) (lf 9298167903037351002136) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 1153057308252569680) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 1153051255569743914) (lf 15906676963) (lf 15906676963)) (lf 9482770504547611443392)) (node (node (lf 123708011454609) (lf 864790096044884020) (lf 123708011454609) (lf 123708011454609)) (node (lf 5839118407) (lf 96768029491236) (lf 5839118407) (lf 5839118407)) (lf 1957999) (lf 3457353))) (node (node (node (lf 11074183301) (lf 138548935098379) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688745) (lf 16577200160) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967193) (lf 8781587004781436207116) (lf 8120967193) (lf 8120967193)) (lf 16443547829)) (node (node (lf 117108257235077) (lf 1026943870007279712) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543145) (lf 936847139521822752) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 7674638256163890004000) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711701987074490430)) (node (node (lf 8117288054694580748428) (lf 105564660269120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575611) (lf 90169349013516) (lf 12953575611) (lf 12953575611)) (node (lf 15504007367) (lf 8707800060372300988486) (lf 15504007367) (lf 15504007367)) (lf 3227925)) (node (node (lf 10773348921001831055364) (lf 963886880033259604) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 876635) (lf 15972810794) (lf 876635) (lf 876635)) (lf 1144046262788374702) (lf 3195229))) (node (node (node (lf 147335430619140) (lf 810731505474502680) (lf 147335430619140) (lf 147335430619140)) (node (lf 106114751766673) (lf 14765416540) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070875) (lf 891794094777778196) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 10671546503) (lf 963856092365504536) (lf 10671546503) (lf 10671546503)) (node (lf 34638576050203) (lf 108863664209962) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010214945) (lf 8191345248612301635616) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841345)) (node (node (lf 122606352326811) (lf 1144013271868620852) (lf 122606352326811) (lf 122606352326811)) (node (lf 35737953509409) (lf 103364025614356) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315742819) (lf 9445723872015111913552) (lf 7315742819) (lf 7315742819)) (lf 3227941)) (node (node (lf 11745419399) (lf 1144052855360962684) (lf 11745419399) (lf 11745419399)) (node (lf 15034097808) (lf 140750105870396) (lf 15034097808) (lf 15034097808)) (lf 132507192107217) (lf 3195245))) (node (node (node (lf 11678236806) (lf 98967590404148) (lf 11678236806) (lf 11678236806)) (node (lf 93091568025198314593337364) (lf 806229005090111500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890928797) (lf 7305631313796454940698) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492573)) (node (node (lf 10404368998033136959498) (lf 1080958478770372632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1423172670715281460) (lf 1062958375723958342) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1153045214430625952) (lf 8781587017975575740452) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 116061638510497148122693696)) (node (node (lf 1297071879269629976) (lf 1135030261869674592) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 141300197630113) (lf 122056126218266) (lf 141300197630113) (lf 141300197630113)) (lf 1639371844329750628) (lf 3391797)) (node (node (lf 103915728511141) (lf 9298167925027583557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241820693) (lf 129757271130206) (lf 6241820693) (lf 6241820693)) (lf 16174948529) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 98965710725172) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 9298276037806919712880) (lf 61026049810471) (lf 61026049810471)) (node (lf 794711) (lf 8117414146134136815628) (lf 794711) (lf 794711)) (lf 8121131061)) (node (node (lf 14161240211) (lf 1144016569598197818) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 990890334245060628) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8191345245313766752282) (lf 140202833862815) (lf 140202833862815)) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 9372026936926361485336) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 1071977665580089436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 8781587024572645507120) (lf 16443613413) (lf 16443613413)) (lf 3260675)) (node (node (lf 8265006124671624773776) (lf 864793394579767354) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15436792007) (lf 120957285662756) (lf 15436792007) (lf 15436792007)) (lf 110621361578709332567834670) (lf 3260747))) (node (node (node (lf 1237127) (lf 1008901980485607470) (lf 1237127) (lf 1237127)) (node (lf 1369155863667154990) (lf 12013928496) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6376104027) (lf 9445723834631716569100) (lf 6376104027) (lf 6376104027)) (lf 974951)) (node (node (lf 7822230220957885309074) (lf 1144037460319125600) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 999897534305124384) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 9445579730438756728864) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887615)) (node (node (lf 8117414157133615890572) (lf 131952939335792) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 108861046964236) (lf 12819325103) (lf 12819325103)) (node (lf 16175128805) (lf 8707854103567829532742) (lf 16175128805) (lf 16175128805)) (lf 3162395)) (node (node (lf 125906229502117) (lf 1008923975818674262) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 114361021104176) (lf 5436465223) (lf 5436465223)) (lf 62129856946257) (lf 3342685))) (node (node (node (lf 85771571798148) (lf 1008889889079164952) (lf 85771571798148) (lf 85771571798148)) (node (lf 8855301943827497287824) (lf 14899142750) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1810525) (lf 7674737328758622568468) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 1677910037) (lf 1134992878205894680) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 122057803939882) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490641) (lf 8707863089876363362336) (lf 141302345490641) (lf 141302345490641)) (lf 70927023743073)) (node (node (lf 122608365609119) (lf 1135009371148746810) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268288176160) (lf 122055723565076) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181459499) (lf 8781713142954398154832) (lf 7181459499) (lf 7181459499)) (lf 3162411)) (node (node (lf 10920724719606218145828) (lf 9371954891426951331886) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6107586579) (lf 129755660517446) (lf 6107586579) (lf 6107586579)) (lf 16175194289) (lf 3342701))) (node (node (node (lf 11879587985) (lf 117659288076374) (lf 11879587985) (lf 11879587985)) (node (lf 134702859460757) (lf 846775145632071692) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008927827197329564) (lf 8781370839695903424538) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 8264952076524132401176) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665325) (lf 1153030368271532102) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789603) (lf 999907975236206634) (lf 15369789603) (lf 15369789603)) (lf 141304358904033)) (node (node (lf 1297089473536073752) (lf 1135039057962696816) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 9445602264933595480224) (lf 90170691190816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104396091627) (lf 3424567)) (node (node (lf 130304812916909) (lf 9298239982621621616704) (lf 130304812916909) (lf 130304812916909)) (node (lf 16443482325) (lf 140753327095916) (lf 16443482325) (lf 16443482325)) (lf 111830139851395718072385586) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 9150666041026793046100) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 8781343810401557757964) (lf 1761367) (lf 1761367)) (lf 2007219)) (node (node (lf 114910844559501) (lf 139649520631934) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857884217955877012) (lf 1112503466565697548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690001951) (lf 7305757414586021543962) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180253)) (node (node (lf 981886983818403986) (lf 9298023787849274884120) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557138605) (lf 1062963869255565392) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 1071971067906097194) (lf 1876069) (lf 1876069)) (lf 141303956250849)) (node (node (lf 123705863954577) (lf 9150666011339979096094) (lf 123705863954577) (lf 123705863954577)) (node (lf 811075) (lf 114359947362336) (lf 811075) (lf 811075)) (lf 139104396091565) (lf 3277117))) (node (node (node (lf 1089541) (lf 1008889885857349643) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 12013633548) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967253) (lf 8191246158425383026700) (lf 8120967253) (lf 8120967253)) (lf 16712114405)) (node (node (lf 10182981044251920580612) (lf 1135012668878323776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2023575) (lf 936847139119169562) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479582) (lf 8781713113267584204826) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9335178535360133824700)) (node (node (lf 121506840682637) (lf 783718704608559144) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523358271) (lf 1153043562411065438) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 8781541995173441486908) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 2886000675) (lf 1008911881190768704) (lf 2886000675) (lf 2886000675)) (node (lf 22012362822) (lf 11811553322) (lf 22012362822) (lf 22012362822)) (lf 132507192090799) (lf 3293521))) (node (node (node (lf 106507) (lf 1144037459110920259) (lf 106507) (lf 106507)) (node (lf 97318524493969) (lf 13289021510) (lf 97318524493969) (lf 97318524493969)) (node (lf 104576584825608357357961242) (lf 7674566191972782178324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2039929)) (node (node (lf 2080579607) (lf 1144050654458658936) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 891811143516471332) (lf 12953526425) (lf 12953526425)) (node (lf 6510321697) (lf 8781541979780278698016) (lf 6510321697) (lf 6510321697)) (lf 9445881521099733975230)) (node (node (lf 52231030448159) (lf 1008901984512376878) (lf 52231030448159) (lf 52231030448159)) (node (lf 17114325151) (lf 130851279847436) (lf 17114325151) (lf 17114325151)) (node (lf 136355549855972) (lf 9445732873716808532038) (lf 136355549855972) (lf 136355549855972)) (lf 3440927)) (node (node (lf 8412526040113757855876) (lf 1117015864433901664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449862223) (lf 140749300564016) (lf 7449862223) (lf 7449862223)) (lf 70926084186193) (lf 3342687))) (node (node (node (lf 11745239175) (lf 102265051545658) (lf 11745239175) (lf 11745239175)) (node (lf 1482931) (lf 15972810803) (lf 1482931) (lf 1482931)) (node (lf 1567320846489067604) (lf 8117504222524730900500) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 17114816699)) (node (node (lf 828750302635278484) (lf 8855193843688383250456) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126003273486450842) (lf 1112497972228702268) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345474209) (lf 936838887815594020) (lf 141302345474209) (lf 141302345474209)) (lf 70926889525345)) (node (node (lf 14966841503) (lf 1080969474155085888) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 90170288537626) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 9445732885811436437596) (lf 16846282987) (lf 16846282987)) (lf 3326251)) (node (node (lf 12416589993) (lf 8265096213702441074752) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 129756331606096) (lf 14698602707) (lf 14698602707)) (lf 16175177937) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 1062952877965025420) (lf 9371972933313251541088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568553951430) (lf 8191075021639542636556) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056371)) (node (node (lf 1812111379) (lf 864790094165835828) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 1153019920293822476) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 8781541976481743814682) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719037)) (node (node (lf 103914654638235) (lf 8855401009271242670104) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 1153035862406725683) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603340847750594596) (lf 1153042459476590634) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 9482770506747171700928)) (node (node (lf 123708011454621) (lf 837765199745728558) (lf 123708011454621) (lf 123708011454621)) (node (lf 15302557828) (lf 130852622024736) (lf 15302557828) (lf 15302557828)) (lf 1135039063399415980) (lf 3440961))) (node (node (node (lf 10000375941) (lf 11544002627) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731410598) (lf 9933086740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120868889) (lf 8117504218126684389388) (lf 8120868889) (lf 8120868889)) (lf 16980549845)) (node (node (lf 117108257235091) (lf 1144030863249358932) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639465) (lf 806234503990509600) (lf 3825639465) (lf 3825639465)) (node (lf 6510338141) (lf 1062937480237760544) (lf 6510338141) (lf 6510338141)) (lf 115457138711704186634747998)) (node (node (lf 121508719730837) (lf 1080956280015552552) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228243487) (lf 81373255860236) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012121219110) (lf 9445804925813288452156) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293453)) (node (node (lf 1017911383462019235) (lf 1116998272247857216) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 647179) (lf 14764703786) (lf 647179) (lf 647179)) (lf 140203773485231) (lf 3359067))) (node (node (node (lf 147335430619140) (lf 756688309945958424) (lf 147335430619140) (lf 147335430619140)) (node (lf 106114751766697) (lf 13960110160) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853147) (lf 9445453623052120358932) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 14429659287) (lf 810733705034629144) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 1071955128611618852) (lf 16711622809) (lf 16711622809)) (node (lf 8657838161) (lf 8707800039481580060704) (lf 8657838161) (lf 8657838161)) (lf 70927023841401)) (node (node (lf 88521357615255) (lf 1008905283047260212) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221944865) (lf 90169885884436) (lf 35738221944865) (lf 35738221944865)) (node (lf 136355549839528) (lf 8191345275000580702288) (lf 136355549839528) (lf 136355549839528)) (lf 3211553)) (node (node (lf 15503532199) (lf 1144046258291196016) (lf 15503532199) (lf 15503532199)) (node (lf 1513271053890756686) (lf 122058407919676) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13577312605488510795824) (lf 3408231))) (node (node (node (lf 10604380294) (lf 131951865495664) (lf 10604380294) (lf 10604380294)) (node (lf 1482805) (lf 17181335680) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 9445669795834234535956) (lf 121510733455517) (lf 121510733455517)) (lf 70926889607277)) (node (node (lf 101165808427156) (lf 954857689203769368) (lf 101165808427156) (lf 101165808427156)) (node (lf 68723839311931) (lf 990900781685899334) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 8117504231320823922724) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926620958785)) (node (node (lf 53328528793625) (lf 1135024764311535702) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288670369) (lf 108861986488346) (lf 106115288670369) (lf 106115288670369)) (node (lf 68727060930667) (lf 9445795937305731367006) (lf 68727060930667) (lf 68727060930667)) (lf 3211569)) (node (node (lf 10994736881380318601226) (lf 9298122889031309770816) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6241820755) (lf 129757136912476) (lf 6241820755) (lf 6241820755)) (lf 132507057660081) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211649) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 9298276029010826690656) (lf 26941189349415) (lf 26941189349415)) (node (lf 712789) (lf 936825693676060684) (lf 712789) (lf 712789)) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 1035930178541109306) (lf 10403094675) (lf 10403094675)) (node (lf 1564851) (lf 98416223141908) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 8707800036183045177370) (lf 123710025195679) (lf 123710025195679)) (lf 139104664527069)) (node (node (lf 121506572230805) (lf 9371954879332323426328) (lf 121506572230805) (lf 121506572230805)) (node (lf 7084401006900703232156) (lf 999920075568562268) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876195) (lf 7674737344151785357360) (lf 1876195) (lf 1876195)) (lf 9482761497348356702400)) (node (node (lf 7084274890716363292816) (lf 1008905284121002036) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6912860231) (lf 103365099356196) (lf 6912860231) (lf 6912860231)) (lf 69826572574827) (lf 3162443))) (node (node (node (lf 1220741) (lf 138548935098435) (lf 1220741) (lf 1220741)) (node (lf 62126769446959) (lf 12013830180) (lf 62126769446959) (lf 62126769446959)) (node (lf 991257) (lf 9445669791436188024844) (lf 991257) (lf 991257)) (lf 16443416757)) (node (node (lf 117110136316053) (lf 1080987065535823968) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705081) (lf 936836691409895456) (lf 8120705081) (lf 8120705081)) (node (lf 6510338129) (lf 7305757417884556427296) (lf 6510338129) (lf 6510338129)) (lf 115457101795695841518534718)) (node (node (lf 8117414157133615939732) (lf 116559776546900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575599) (lf 9395585036) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 8781587036667273412678) (lf 16040911047) (lf 16040911047)) (lf 3277077)) (node (node (lf 10773348927598900822020) (lf 1008922876307046484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328519692063621130) (lf 17180917802) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1144046262788341934) (lf 3244381))) (node (node (node (lf 95118293082253) (lf 864774701003046936) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751733905) (lf 16577691740) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569883) (lf 936830091722571796) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 14429708439) (lf 1008892088639291416) (lf 14429708439) (lf 14429708439)) (node (lf 67623924883483) (lf 114361222430762) (lf 67623924883483) (lf 67623924883483)) (node (lf 123710025212113) (lf 8707854082677108604960) (lf 123710025212113) (lf 123710025212113)) (lf 70927023808625)) (node (node (lf 10805829783) (lf 864793393506025530) (lf 10805829783) (lf 10805829783)) (node (lf 70922862469153) (lf 108861583835156) (lf 70922862469153) (lf 70922862469153)) (node (lf 8255283307) (lf 8707863116264642429008) (lf 8255283307) (lf 8255283307)) (lf 3309861)) (node (node (lf 15503581351) (lf 8265006131814288850990) (lf 15503581351) (lf 15503581351)) (node (lf 16107839632) (lf 114362497499206) (lf 16107839632) (lf 16107839632)) (lf 132507192107185) (lf 3244397))) (node (node (node (lf 10805715085) (lf 102266125287482) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 806232303625043980) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218653) (lf 7674566195271317061658) (lf 139103322218653) (lf 139103322218653)) (lf 70926889492541)) (node (node (lf 10404369013426501148682) (lf 1116987275789402136) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1423205656265465914) (lf 1112518863621029958) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6913040483) (lf 891816085010481194) (lf 6913040483) (lf 6913040483)) (lf 141304359002361)) (node (node (lf 1297089471455674392) (lf 1144037461124431968) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 7121298999747529801888) (lf 129752707727386) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1639378441600868458) (lf 3424565)) (node (node (lf 97318390243469) (lf 9371954901322555981888) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804051) (lf 130856782774366) (lf 14832804051) (lf 14832804051)) (lf 141303419117745) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 105562780491840) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 9372063014101892137072) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 991319) (lf 8707709956493916209164) (lf 991319) (lf 991319)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 1008911879311720512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564823) (lf 999897533499818004) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 8707854079378573721626) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131228)) (node (node (lf 88521223348365) (lf 94568604467230) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298010295745849426076) (lf 1153042459476590643) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941733) (lf 7674737350748855124028) (lf 1941733) (lf 1941733)) (lf 3293443)) (node (node (lf 8265006124671624741008) (lf 1008908582655885370) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14362927238) (lf 122056797306916) (lf 14362927238) (lf 14362927238)) (lf 110620845065368920025317422) (lf 3293515))) (node (node (node (lf 1368199) (lf 1080969471201927232) (lf 1368199) (lf 1368199)) (node (lf 1369155863667154984) (lf 11812134960) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 6241869907) (lf 8781650055176219508748) (lf 6241869907) (lf 6241869907)) (lf 2040055)) (node (node (lf 7822230218758660702340) (lf 1117024658647875696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 1062947929088426016) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 7674737335355692335136) (lf 53332689952801) (lf 53332689952801)) (lf 141304358756543)) (node (node (lf 1302559) (lf 136350985846904) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 114358605185036) (lf 12819325087) (lf 12819325087)) (node (lf 16711999717) (lf 8781641079862801956934) (lf 16711999717) (lf 16711999717)) (lf 3195163)) (node (node (lf 8412526040113757855906) (lf 1080981569856733270) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6376005711) (lf 120958090969136) (lf 6376005711) (lf 6376005711)) (lf 62129856946225) (lf 3162463))) (node (node (node (lf 94567664820356) (lf 1080947483117223960) (lf 94567664820356) (lf 94567664820356)) (node (lf 8855301943827363070096) (lf 15838576691) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12839492374438441861204) (lf 8191246162823429537812) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980599003)) (node (node (lf 2214797333) (lf 1144000077460652056) (lf 2214797333) (lf 2214797333)) (node (lf 138001394393243) (lf 129754385449002) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025113761) (lf 8781650066171335786528) (lf 123710025113761) (lf 123710025113761)) (lf 70927023743041)) (node (node (lf 10671579287) (lf 963875883843240000) (lf 10671579287) (lf 10671579287)) (node (lf 96718788228420168508112928) (lf 129752305074196) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16040960235) (lf 9445795929609149972560) (lf 16040960235) (lf 16040960235)) (lf 3195179)) (node (node (lf 1333096279248805926) (lf 7084387492795500675124) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 102157552558725185994768402) (lf 130855172161606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141303419363537) (lf 3211631))) (node (node (node (lf 14027071633) (lf 123156846215264) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 891811141905858572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232520860) (lf 9445453626350655242266) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 114852675792889672658419772)) (node (node (lf 120407194837147) (lf 8855247886883911794712) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 990906273405468723) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772475619) (lf 1062958370958917674) (lf 15772475619) (lf 15772475619)) (lf 141304224751809)) (node (node (lf 88521357631633) (lf 1144050655263965304) (lf 88521357631633) (lf 88521357631633)) (node (lf 9445602264933327044768) (lf 10737762336) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127639781) (lf 3359035)) (node (node (lf 130304007577741) (lf 9372026958916594040896) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832803989) (lf 140753461313646) (lf 14832803989) (lf 14832803989)) (lf 2023669) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 846773498580074636) (lf 9298239993616737894484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376054855) (lf 6936696424625011425292) (lf 6376054855) (lf 6376054855)) (lf 2023635)) (node (node (lf 936845490254913676) (lf 1080959577745129518) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 516153) (lf 990890333708189708) (lf 516153) (lf 516153)) (node (lf 69825364451415) (lf 7674737332057157451802) (lf 69825364451415) (lf 69825364451415)) (lf 139105067180221)) (node (node (lf 981886983952621714) (lf 8265096191712208519192) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472885) (lf 1112518864292118608) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520101) (lf 1153035862406725674) (lf 59930162520101) (lf 59930162520101)) (lf 141303956119745)) (node (node (lf 88521223381137) (lf 864785697729937448) (lf 88521223381137) (lf 88521223381137)) (node (lf 1867988) (lf 120957017227296) (lf 1867988) (lf 1867988)) (lf 139104127590573) (lf 3309885))) (node (node (node (lf 1409392645) (lf 1008889885857701912) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 16577036300) (lf 16040468655) (lf 16040468655)) (node (lf 6510256153) (lf 8707754992490189996044) (lf 6510256153) (lf 6510256153)) (lf 16712114389)) (node (node (lf 10182981059645284720658) (lf 1144019868133081152) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9076653869361316282518) (lf 1112503467505221658) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 9445795899922336022554) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445872510601273245884)) (node (node (lf 121508719763613) (lf 837761900137103400) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228341807) (lf 1071986461069115443) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 9445624781828193304636) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 6644129827) (lf 1026926279700283456) (lf 6644129827) (lf 6644129827)) (node (lf 647235) (lf 12616957994) (lf 647235) (lf 647235)) (lf 132507192058031) (lf 3342673))) (node (node (node (lf 221195) (lf 1117024657037197379) (lf 221195) (lf 221195)) (node (lf 106114751783057) (lf 13288529990) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967087323) (lf 8191075026037589147668) (lf 14967087323) (lf 14967087323)) (lf 13872528070710259515448)) (node (node (lf 10268893331) (lf 1144052853481914492) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 936847139790258212) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 9445624766435030515744) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 52228882915351) (lf 1080959578550435886) (lf 52228882915351) (lf 52228882915351)) (node (lf 9371810785588751483038) (lf 140746884644876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1117024664420122792) (lf 8781713137456840015942) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3490079)) (node (node (lf 3154452519) (lf 1135030262943416416) (lf 3154452519) (lf 3154452519)) (node (lf 1712209) (lf 108864268189756) (lf 1712209) (lf 1712209)) (lf 70926084186161) (lf 3514795))) (node (node (node (lf 11745353873) (lf 105563586428992) (lf 11745353873) (lf 11745353873)) (node (lf 1532083) (lf 15973376110) (lf 1532083) (lf 1532083)) (node (lf 123709890978005) (lf 8191291198819703324692) (lf 123709890978005) (lf 123709890978005)) (lf 16846250171)) (node (node (lf 87971199107220) (lf 810742501127651352) (lf 87971199107220) (lf 87971199107220)) (node (lf 1126004372998078618) (lf 990895284127760444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345375905) (lf 7674638258362913259556) (lf 141302345375905) (lf 141302345375905)) (lf 70926889525313)) (node (node (lf 8191210140627843104918) (lf 1116998271174115392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 10335109146) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126030764565946594) (lf 8781713149551467921500) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359023)) (node (node (lf 828759099802173604) (lf 8855392024062220468288) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430134419) (lf 130855843250256) (lf 14430134419) (lf 14430134419)) (lf 16175177905) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 1062952877763625100) (lf 9150666047623862812768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951382) (lf 8781370831999322030092) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1859795)) (node (node (lf 5570207763) (lf 864793392700719162) (lf 5570207763) (lf 5570207763)) (node (lf 1515687) (lf 806229005626982420) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 9445624763136495632410) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653533)) (node (node (lf 121506840682651) (lf 9371909843336049639448) (lf 121506840682651) (lf 121506840682651)) (node (lf 103915996946589) (lf 1153035865829670992) (lf 103915996946589) (lf 103915996946589)) (node (lf 1603345245797105700) (lf 1062971565098647594) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 9482770506747171569856)) (node (node (lf 106113677861009) (lf 1080959579624177710) (lf 106113677861009) (lf 106113677861009)) (node (lf 15302557828) (lf 140748226822176) (lf 15302557828) (lf 15302557828)) (lf 1135037413930598572) (lf 3547567))) (node (node (node (lf 11074117765) (lf 105563585798208) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 12013748250) (lf 1450033) (lf 1450033)) (node (lf 991329) (lf 8191291194421656813580) (lf 991329) (lf 991329)) (lf 16980549813)) (node (node (lf 117108525670547) (lf 1008923973939626070) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639449) (lf 98417028448288) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051153) (lf 1071944679626719264) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711704186634747966)) (node (node (lf 121508719730829) (lf 98967590502452) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 84671790792716) (lf 8523341871) (lf 8523341871)) (node (lf 13208400238163494748198) (lf 8117504250012521594950) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3326221)) (node (node (lf 1351717) (lf 1135012670757371968) (lf 1351717) (lf 1351717)) (node (lf 745539) (lf 14898937898) (lf 745539) (lf 745539)) (lf 1144046262788374758) (lf 3490139))) (node (node (node (lf 147335430619140) (lf 94568201715736) (lf 147335430619140) (lf 147335430619140)) (node (lf 97318390276241) (lf 13959618640) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967070931) (lf 7674584206371291693076) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 10671546515) (lf 864776900563173400) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 1153019921904435236) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 8781587015776552484896) (lf 6510223393) (lf 6510223393)) (lf 70927023841393)) (node (node (lf 10805829787) (lf 1080962877085319220) (lf 10805829787) (lf 10805829787)) (node (lf 70922862567473) (lf 9932455956) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 8707854109065387671632) (lf 1925227) (lf 1925227)) (lf 3277089)) (node (node (lf 11745419427) (lf 1135043457082949752) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353681) (lf 129754989428796) (lf 132506252353681) (lf 132506252353681)) (lf 16175194349) (lf 3424615))) (node (node (node (lf 11678122118) (lf 837761899331797032) (lf 11678122118) (lf 11678122118)) (node (lf 33538661720085) (lf 17181892736) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053766813) (lf 8707863083279293595668) (lf 139103053766813) (lf 139103053766813)) (lf 68727732019293)) (node (node (lf 1269787) (lf 963864888458526744) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 999907980940656710) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005126304) (lf 8191291207615796346916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926084087873)) (node (node (lf 53330676293663) (lf 1080987066341130336) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695665) (lf 114359544709146) (lf 141300197695665) (lf 141300197695665)) (node (lf 68727060930661) (lf 9445804944504986124382) (lf 68727060930661) (lf 68727060930661)) (lf 3309873)) (node (node (lf 10994736881380117200906) (lf 8855446067257749012544) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995624981) (lf 130856648556636) (lf 51132995624981) (lf 51132995624981)) (lf 17248952529) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 10470162499) (lf 1106053) (lf 1106053)) (node (lf 34637904994347) (lf 9372063005305799114848) (lf 34637904994347) (lf 34637904994347)) (node (lf 8120885333) (lf 7674638245168773726220) (lf 8120885333) (lf 8120885333)) (lf 2007157)) (node (node (lf 14161191059) (lf 1080966174814896186) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 846775146168942612) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 8781587012478017601562) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527037)) (node (node (lf 103914386186381) (lf 9150666008041444212760) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 1071977664975962163) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 8191246178216592326704) (lf 15369789605) (lf 15369789605)) (lf 3162371)) (node (node (lf 8264866511433774596240) (lf 1080962878159061044) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 56630687948871) (lf 108862657576996) (lf 56630687948871) (lf 56630687948871)) (lf 69826438291503) (lf 3195211))) (node (node (node (lf 1351813) (lf 123156845822019) (lf 1351813) (lf 1351813)) (node (lf 62126769446953) (lf 1466410) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449786155032) (lf 8191345237617185357836) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 991351)) (node (node (lf 6641530511650192507012) (lf 1117015862554853472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 1112503467907874848) (lf 3825541145) (lf 3825541145)) (node (lf 8657838175) (lf 8117414157129253093408) (lf 8657838175) (lf 8657838175)) (lf 141304358985951)) (node (node (lf 8117414157133615939724) (lf 117659288174678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575583) (lf 96766418878476) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 9445669823322025230406) (lf 15503777959) (lf 15503777959)) (lf 3293461)) (node (node (lf 125905424130211) (lf 1080980470345105492) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 103365904662576) (lf 1925339) (lf 1925339)) (lf 1974385) (lf 3277149))) (node (node (node (lf 95118293049477) (lf 954846693550620696) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320616) (lf 14898937907) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 7674638249566820237332) (lf 16846119067) (lf 16846119067)) (lf 8255266875)) (node (node (lf 14429642887) (lf 1080949682677350424) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 135803645329450) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490653) (lf 8781641058972081029152) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808609)) (node (node (lf 12819112095) (lf 1008908581582143546) (lf 12819112095) (lf 12819112095)) (node (lf 96716463925156082222497824) (lf 114359142055956) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742763) (lf 8781650092559614853200) (lf 7315742763) (lf 7315742763)) (lf 3375401)) (node (node (lf 1384489) (lf 9371810776238875213870) (lf 1384489) (lf 1384489)) (node (lf 131956429430928) (lf 120959567364166) (lf 131956429430928) (lf 131956429430928)) (lf 17248952559) (lf 3260781))) (node (node (node (lf 11879456909) (lf 105564660170816) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 98415686270988) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 8191075029336124031002) (lf 139103053717661) (lf 139103053717661)) (lf 70926889361469)) (node (node (lf 10404369013426299748362) (lf 1135001674298916888) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1423205656064114740) (lf 1071965574978715718) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 15504023779) (lf 936857579513495594) (lf 15504023779) (lf 15504023779)) (lf 141304359002353)) (node (node (lf 10625756967207516225560) (lf 1080989265364385892) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933595545776) (lf 130852219371546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1639378441399517284) (lf 3359031)) (node (node (lf 130304007577765) (lf 9298194946625347829824) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785941) (lf 140752387571806) (lf 121510330785941) (lf 121510330785941)) (lf 9445818464107209818288) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 123154966773771) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852390) (lf 9372081028500401651824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 712729) (lf 8781496932788888633356) (lf 712729) (lf 712729)) (lf 8389566549)) (node (node (lf 1220629) (lf 1026926277821235264) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 1071955127537877012) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 8781641055673546145818) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131196)) (node (node (lf 103914654638229) (lf 864778000343236638) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808193998979228) (lf 1153042462899437660) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676901) (lf 8117459208518689669180) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 8265006124671490523280) (lf 1080966176693944378) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15436669062) (lf 129753378816036) (lf 15436669062) (lf 15436669062)) (lf 110621361578709332567638062) (lf 3342667))) (node (node (node (lf 1630343) (lf 1080987063388209163) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 16577331248) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255152219) (lf 8781713105571002810380) (lf 8255152219) (lf 8255152219)) (lf 2089207)) (node (node (lf 7822230220957683957892) (lf 1135039057157390448) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 1153019921635999776) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 8117459193125526880288) (lf 70925010329633) (lf 70925010329633)) (lf 140204578824415)) (node (node (lf 18144022454295) (lf 138550009102460) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325179) (lf 120955675049996) (lf 17114325179) (lf 17114325179)) (node (lf 16712081639) (lf 9445723866517553774662) (lf 16712081639) (lf 16712081639)) (lf 3277083)) (node (node (lf 8412490009117514285188) (lf 1117010366875762774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449747535) (lf 122057602613296) (lf 7449747535) (lf 7449747535)) (lf 70926084202577) (lf 3211615))) (node (node (node (lf 94568470151309) (lf 1116976280136253464) (lf 94568470151309) (lf 94568470151309)) (node (lf 1466419) (lf 15839158380) (lf 1466419) (lf 1466419)) (node (lf 1567305453124927572) (lf 8707754996888236507156) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 16980598971)) (node (node (lf 3825410069) (lf 774706007527112728) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844221082) (lf 130853897093162) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490593) (lf 9445732852826087604256) (lf 141302345490593) (lf 141302345490593)) (lf 70927023611969)) (node (node (lf 12819095707) (lf 1008911880117026880) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 130851816718356) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726115) (lf 9445804936808404729936) (lf 15906726115) (lf 15906726115)) (lf 3244331)) (node (node (lf 11879653543) (lf 9371954894725486215220) (lf 11879653543) (lf 11879653543)) (node (lf 14430150867) (lf 140750776959046) (lf 14430150867) (lf 14430150867)) (lf 141303419363505) (lf 3260783))) (node (node (node (lf 14027202705) (lf 131952939237488) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 1112497969007476748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135028616763703452) (lf 7674584209669826576410) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 114852675792889672658288700)) (node (node (lf 837756402579759250) (lf 8264979098121896673304) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399599773) (lf 990906275217506384) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 990906273405468714) (lf 15504007331) (lf 15504007331)) (lf 141304224686305)) (node (node (lf 106113677910173) (lf 864785697058848798) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602263833815416992) (lf 96767761055776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104127639725) (lf 3522875)) (node (node (lf 103915460010125) (lf 9298276011418640646208) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206549) (lf 7674512144379207122956) (lf 134705007206549) (lf 134705007206549)) (lf 2056437) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84c1368c529d030fac2314cf980f22f52629ccf700f201bc00b8c53075236bc05e83eb08c633e2719caf3027a0eb41d48e411c663a043e84af39ca23a341a68ae507563a3c749857515e634cc645807908a601b4038801d020e0ee419d866705c13a4e3e987d710061f843b6878504760bd410982cf00e201cc03c801d190e114c0834e8587562f545ed80790aea01c474287d29d1f0eac74785751a6601e4038821304761db4401878305ea3a461688cfc9d1f1f4c3eb88030fc21db43c2823b05ea084c168807100f233da746ce5115ca32f472080790fa601c440182130eda08ec1a78cc71d1717bc26d83d69d131f843c24e798f121cba72bc4d9088e36e271ec13d1cf133ee1d6805095cb395c09e83bd15ca05640a78d211c8a32243e888010e760eb41d480f518330b4467d4ae59cae04f41de83ab1c7a34846918cb502c2058c2ba8c850fa21f4c3eb880110061f8439d874d0f6e2b94026c3ad07520132572cc1915ca0efc69283bd1a420eb41d480f3011a31647348d1f1d0e349c269835502f13a1e35c84470256135c23d8e7d09411d3e3f0874e9c7b395c09e8e3d17053a1640182131cf71db411d4e3d875638f41a68e7a98270eb41d487d1009a200439d80f505a2304a741c8030f653a06400873b195139fe39d813d075a0ea47198ca9995203d273ec3f7082132a61688ca89cf71f4c401874d1cf3133c0bc4e6b8982118272bce57178d39a61d48e6a9caf0efc72b83bd075a0eac7348bdb17b22f745248bdf1cba137c35c8bd7094a129c713844f167601d40368e77807610423e7c7cf0ffe203a73ac4a71ce7113c738c643082139be1d683ab0426398c67e4e6d80ea390c00b806c9cd30efc72b83bd07560ea45c18bdb1cba15d47348bd69cd713242304e698992399e3eb8d9708c139961d683ab042632a4731c2d103d9398622384a49cbf021c0384e5d97b2396e5ee8bdf1cb3111c35c8e589c6b0ef41df83ad0756331c6608cc51c6a1ae465f84471cb3135c2524e579ca20eac5ed85750fae1f843db87d310061db45e3834f0476084c03880750eda0ea41a7823b042601cc00b803b1706134c72b846117ad395e40a8b8309a61bcc3548a49077a2f6422384a908220fd41c44e558062394e291838a9ca30eac5ed85750fb2393e3e1872d075a014459d4e4d812a1a8a725c0951c93114c0804e4788ea26bc02a88a49c8b0eac2ba8d409c8701d4092805a9c830eac2ba8cc29c7f168c2fb4e3d8aea2f6a71dce170f4938e61d58e2c9c6f190c31f84a8995f32bc1688cb89c6b330c7138c089c6705640b08c729bcb37cc0468de48e7f1f8439f4e318bbe16ca346c6b909491a0e341868d0c2938be0d7820a809b1f443ec88010f861cec396804c9c5b38740274e2b8a0a38a61f5838c9c4f19ec712c5751afa0142711c5751c43382c3dc436386c60dc41534e1f84d609a40114e1d9afa15d270dc4c1099e334a70cc1d70479385e3e1876e9c2b05642514e139c26385425a84c11ac938567098d53095a3562709c4b7099a130c6a64e11806a0ff41c44e0f82aa055c1534e0d804e014c6be85729c171f0c3ec4e09806e0e32703c3b70945168e2d183b89c0b03442074dc78c7e0cfc6e346c58c7e1b122c1c095004506ee2c181bb0411380e2ee83d69c030fe430a4dff8a3a16226fec5ef07a137ee2f783d69bf3136423e4df78a0a0e3a3cfc79f076937d639787890f4d192e31e864a9be7009c027480b87d611e23fcc7f9101537c640187d29b1b18f46c64def859a363216cc26305b137b6406880a9bd70a741be4de9811a03ca026c04d000a03ca6f3c04d1bcb03cc6f1cd7f0e4937861ef84109bbf14141c547758ffe1dd23bec80d0ef9377628986149bb7172c2e385c11ab5376630586a09baf0d0c2d845818c5616026eac51d071509ce13082729ba718fc32c86c08ff320343fc4dd185760dda2c2c5850bfd373e3c687fd8ffe1ff2142c2650509373632c869e8ff7099415d82808b03160434f47738ee61fea6e5c1751b931c9c3f5c8030e991c8e39187eb0bf51dce40387729b8f199436247778e461ddc1444dc58c660a0a13fc26504fd0a0e132828285af098c16b4dc38aae15d26e0c6590d8503a606380e88e6b23d421288ec8d4f1f8439a46a3889a040213ec26504f917fe35385ff0d4536fe32180cd07be103a16fc26705bd0dfe31686a481db17fc305840281cf03b414880e686f70dfc146837a9b7b27d450986eb142d36ee4fc8a1b0da628726dcc12107fa11ea6dbc095020136d60928db38062016a6d8c11d06df00b402d436186de0d841534daf805a04ac02d4dad80620e2a3b4c7690ffe1dea6d5c03100b90b2616182c9033936a60fa805c9b4f03340754da589ba129a6d1c2391b431c9c401876c83d701240f54d9f90021d6a6cec0511b3711846ccc72b1b2f1f843db471f8e3e1d8a6cac55d07711d563e187548ebb200c3ae4d9388a60ee26bdc0291af6013a6c8c5d907a9013e022804e9b1f156410c81ea9b1b188c3254d8b8596079a3f6c8070fd936262de85729b0f155c2b94d858a6a0e7a6c1c75b10021c926c0c5d307a935fe400873a9afb1f643e1872c9af706cc6bcc7290ea71fdc3a941cd8c8207341534d77867e19941714d75858a063c0754d7383aa14e20efc1e503be0a9a296c4f50a59) (q (ReplayFast.packedGroup 6 0x14439687270f86200c3b7874d0476084c57a813d02e610c460c4af595ea111c26a84a300e639de1ef8e769d3f05fc3358a7f09aa111c23c847d1d3e05841fe81309d3f05fc33a8a7f09aa19ac2238479094612945ef84471c6e08bc72c8e998d7a3a6274ec01d020e3a6e13382e09d330f7c20882a1007608b40394a7f94fe2f5273fc1731cfb1cec71ac8010e9529fe0bf8a7f19532f6c33d8bd694ff29fc1178ca915e70494721807515e537e62238df8995332a460447518f121d42654c3bf02fe19ac1d683a91c6a04f40b081631cfa19d46618c8b09a630643a688030e7a32a273ecbdd1cb62f7a72ece510771396e22384d70d7211e42508de18c863782728c5650ac6185271ac17f1c6a19d45ed4e35877e0ef472e4a7f94fe394262fc1591cc93176699867b1a5d30661a6817894ff05fc53f8c5f183234cc62e8c2299131dac16887610e7e03d262ec6751a6e139433583ab18ba11346438cfb0e5a1c943e188010fb21dbc3b1873b0ae638d42828c89027a34ec73f8c5a991301cc00b838a98bb19ac1d683a908fa11e4090810f07d6396a60cc66b075a0ef46128d410cea35142728e7d089a3224028872510021cec60c8c5d1cff04841fe848098330eb41d4808d183203da73ec66b075a0ea423e84790242043c1f5805118ba39f46444c5f8cd60eb41d4844709b211f423c8121021e0fac62f8c231cb7316c73f8c8698bf0efc1d683a91cb619d46138c5f191639fe0288e7d804e0234392872910021fdc39d87331cf9396e0ac8e5a9cfb03dc17780a89c7b0d8c15386490e2938d61d683ab042608ec67b82ed03d929fe53f8bd518130ef45ec4a7f97aa08bc1df8c091986309c6a3834d19f61c9c401874d010e29fc74b84d3185304f40bc4c0982fe19d47488a7f877e05fc3358c0914fe0d3467d872d0e4e1f0c401876f0e9a08ec1098e3d00e129fe2238a7f185630a426b8e590d7211f423c816102c6128473e8130981338d46048cfb0e4a200473f4e979cb20dec10688769d2b0dec749c20d12653a4611780869a63350c69a83c51a61350e1df83bd1a853a3e2eb85b29d1b16a4742c20d135539be3e885749b9b111c72c8dcd0949399626f868c9cc7138c1e94e51875a0eac59d8bdb1c4e2f5a722c6b90b6539062ee8e33841a24ea6f4c711094a1c4c32e8d4b8c461a9269fc65f05c134f626284609a3b200c68e4d2785a20bd2692c10b00b534866a283c51a9512263b584890ae9347e2d283b89a3b1f4c2ba4c8585a21dac17a875b10021e02630c4b108c1316616183768ed70eb41d58e628913367c3e8417f82fe122472880751b62316469183ab0ed604f40a78c851a762b963a185750f121f6a3b5c0751b6231641d583a91cda347c2ba87d70fc21edc65f417f95ca394424480750756347409e8159029e34846d88c611c8a15d41e28c8b18be351c69d873b10021dac0bf8d49191f139c7014c618912394403a8ae51a3a04f40ac814f1a4236c43e988030eda31840bfc0750d960d3c11d821300de005c721805b0bfe05fc4524c618fa2200439d8d25078a318469d8c8d1a4e323a69dc3ad075237a2630cc6118c6349e27383d698c331842ee8c629a4b351427383d29a430eb41d583a91a66321c2ba87d110021cec07a82d119ed34765728e51091201d41d683ab075239b40368071002e084c5ea805b023a042c68e85751916317c0468e6f19fa1d8c16887c30e8203da68ec3a90fa61f5c40187e10eda1edc11d834f07a612ac27384611a7d32fe1f98462996b17641eb4ca99d2203d2639c20d10fd1e0e03e870189ba0f4a379c0e3054e184c208448995ca0eac3808e510f0634846918cb51a3a01e42ba87d30fae200c3f0874d102a1edc1e28d2518e6349c1aa84bf0de612240bc4c73875217741eb84ab09c2118468f4c5380f2016c579c05f005e08223c1cae51ca21c041d583a918e60d34654813d197e01e46298d3d10061f4c3c187b31c8a15d417a83c519160b3c6a38af308c234ec08c844d00b600640824d3d80f21d343b68179047612ac10983d700de005c02d8bd9078a12fc2598c8d023234fc2ee8d3c991b32342ee8c8e98a73944572870118e632a409e8cbf00f20d341d683ab0752314c7228575078a351c57981790e9a200c39e87b301e611840468d3b1b5e317a65fc34d075634c469985750fa6200c3a684b902f132a6639834d15ca3a147284c7395ca3944380822f197a390466080790fa21f4c3eb83c51002200c3f08cc50e761d6c3b687b71c6604f46548c73197e0dec663834f10ce229408c85fe997f0ea42ee83d7095613842308cbe99530eb41d48ca89c6701e41d4806d00e2005c1098e6500b608ec6398119069e32fc66384610bba33d625583d695e712ac25f8e031a911c067288ae50e02347403c8d23075a0eac2ba87d110021d6c5798c8502c2114c0368071003a084c08382cf03da33d2579c3ab0e02348c2ba87d310061db43e888010e7639445728d1d00f232d411783ad07522bcc693837b06aa229411d85ff042636bc0388c59027a37a2579c0791d151c067288af3027a05940b08e3316da0d34572822f0756314c2ba8d3300f20b7c67e82d1111e225c44c870106f5314e1a683ad07521f443e987d71002200c3f0873b0e9a1db43c287b701ea03cc0b9823b05f20b44044808d01b2) (ReplayFast.packedGroup 6 0x4dc356867b0aea1f443e987d70fb2200440187e10f861cec3a687850f6e1cb47408ebe8d5b2bfc57e8c2d056e324210fc0fb07760f0c1cb85ab15060d341e0822f1cbe08ac106821f0d5a0dec2ff89af0cea19ec6a946ad8d961ae417089330e1224ea170c137027603bc22980951c6e12a4083826705c2182c326841101860a441ba897f13620cc431c86ad02961d1e408868d8f8e1d1a10fc22f07760f0c2d58a831cbe0834115834d161a04dc229868d043d2c36499891d12720dd40b682c511952a0e1d683ab1aa2389c61945ab875a0eac6668cc91c4e302a1cbc5ab161a13c407d839713ef0eec5f24963884225723b7c09b013210421cbc0fb0b561dbc586822f06f630641a6844707860eec6468ccb027a058424c89f712ca25741dc83970b42258a4fbc4ab077604ac23a8a830cea27ec4f683b9072e16844fb4a8398da2a0c64c4ccb869a111c117837b1c6e332c4b283b91c7e16942b284a900e600ec208860307be1a7c23f4ccb869a2fa433a8e4698330eec5c246f1888e0b3c65582d118ea05843784b0d81f616ac26b8eba950734ec06e81778e7638d40bb476f89562a0c26b83bb045e3a1c1a68b0d18621dbc67d4b0d87760f0c2558a8309ae3a1c1a68447045e0eac665813d02c22c3433a85750fa6200c3a68c1899970dec72f8c8d041a347c4d54c8d9abe17dc33a896508ea27ea541c3c1077608bc665834d1d821dbe39687270f86200c3b7874d047605e41098769827a397a2d5c0fb0ed216aa378c119020516ae1e083bb17c62a0c117837b077616ac666834d07760f0c6ad8447075a0ea4378813d02c2325455a866b160a2c4e17a80f5162335fc3c04b0585a2340a55ac3bb0786356c5838b03132d1bc625286f1102b16b41dc45ab888e2a0c117837b075616ac1a686450aea1f443e987d71002200c3f0873b0eda1e1440a813d02c20eec55a4b0187860eec64b8d3b18d52ad61a6822f156a17dc763812b12d211ec1dc862d0aca1a7a55acec5114120561178c8d0de312940388e3f1d8919161e183bb0cd619d45898d5f161e265a2d5c22f06f60f0c1dd83ab19a2333c33a834f0aea1f443e987d71002200c3f0873b0eda20543c285ab027a058463a83bb156a08f4048823a8b57111c25286a90de2191422384a5047a075c1dc85a30b5627ec2a3862b1b992a0e54183c107760eac6ac8d550cea38747604a8387860eec11784471d0e0d3410f82ad96022c146188cfb0e5a1f0c3b7823b0426397c09e8161056e325210fc34d07860eec1d58e8d027a058458686750aea1f443e987d70fb2200440187e10f861cec3b687850e5a33ec11e823b1506300c048c1c707860eb41d482f505f2098c156832701e60b44048821e961b30d45888b0d056e3262746c34d045e0f0c1dd83ab1cbe12941098e8d0cea15d43e988031cf53a361bd8e8d1abd3a1e1d58ccd19a2302c33a8d278aea1f643e1872d19f51da607d83c307820eec75b8b01160e35545828d5b199a39641a6813d02c2058c64a82b718623a1c0bf8c690cd634ec39d88011a061e0469342b7869a0eb41d48cfb0e5a1c9439387c31002200c3b7873b0e9a08ec11e80f301ea05cc0e3832701220b4415b821f85121da410f4eb781f63adc75e83c107762f8c1d585750fae1f843c287d110021cec1e183bb088e3b0c5f386b91cb2128409e816102c6190c7438ec7869a0bd45b78d3b05a23152762c9ab00aa2592761c3c307762adc6678e59027a05840b18c751d0e34ec6224ebd87563adc2ba87d90f861cb407d8ebd1d830f041dd8cfb185d3af607d83ab1d6e15d43ec87c30e5a3af43e888010e760eec1d683a91cb204f40b08cfb180603d41688c149d7f0eb41d48cfb180634ec07982f902e62ffc044826d01b202ea75ec3c3077633ec6194eb78cd603ec75b8ebb87763ae61e08be29d6f05fc759c3c307762f9a654c6b919513aa61688d0495eb139c57a4cc389c6111c66184789cb71774727c07907a9392e03c80e710a937ee06e817a9bcb117c6a2ce830f4534860b08e4a99831f4c40187a299531c4438582c706ea059411584a5076e16ca646c213047503ee07d8bc682ff39640b18e5a81f705fc07d8ca898c717741ea473190061cc2615c161026d2bd603e8dfa94ff0a741ba40fb81f629fc03c8af5182700c402d847307112bd607d8e7714fd03ee07d8bda932f3aa423c498187f60fd472840fb94fe05fc33a80fb09c22f7a07dc17f0cea2bd453f822f075a0eac1d48cc519820d34690859301f611344c085dd191a30ac6a281431bca304c7598c62930305fc3358a7f15ea19d46628cc1045e0d3469080fb1c9e113411783ab0fb215cc282898108da38ca4c0c481071e00d409840fb8cd611f423c83fd07f604c410680fb0bba0dec6a284b9134903ee4d589c30ff6039c4cb88f305de05b44cf80fb1301348633a8dfd1a413ad61fe8eaa9d6715cc758c3fd006a37da757c0370715331e06e872b0e9e05ea662c07d1cc533066608cc7078a3314756c5dd07a13aae01a838e9d530fec753c3f51cb93a9606e80a49d4717641e84ea1804e2cea74fc7f70e652bd653f84d515ea39de03c83d28397072c1164af594fe05fc33584d5088e11e457a8cc3888e13540ac807d184f38dc2518e7700d92bd60bf866b14fe13542238479075a3a7c6618c27069a))) (q (q (ReplayFast.packedGroup 6 0xe5668f8070869708bc1a542b7845e335415b8161026e39041bd85ff19c60d3c33b8968856f335411789ab06f617fc671834f0cee224a0bfc22f01f602440b982b7113605fc1bd834d088e3a141a6822f041a0ee42d08395135105fe0b2834d045e05fc10685dd09aa3a1472089c306ea11dc16289b7084e23ca44dc2b7027a024426a804d02e608bc0b2816102c631e44ae837b19c60d3c74289ed0cd6226c156495d98f22af40bf85dd0d020b8c106899f11370b4465642b781221354223804d02e608bc72c84a506f60adc244c34d15050ade117837b0912338a026c173012203ec1e1804d11360adc4ae4aa5899627ca15bc13d069a08bc0b081371c820dec2ff89690cea19ec5908c3b163a0adc650495d869a08bc1a584db06f62a921c9c453092604dc1c9895c954b0d341178a828697225c1bd834b08a604dc2ec896486970d2c252489b812201341a68173045e226c1bd8a838bb23a124f6c44708fa11e409883f70b4639c4250489b89aa3ab2026c04d113526ae26d889691370eb41d58b871c4e2cc244bc6b90bba129422981371c65224e10689ae90df19d433d8cd8809b05cc437813d075605844498575166201345b148938cd619d40bf8b8e90df39641d683ab166235645c74489869e0d2e10685a3135505ce04880fb07860d2c09e848902e621bc6708d6702c2329403c834d112e0ab41688d1090df0f0c0b9822f10de0d3473b83c30932136c1bd85ff112622561c989ec90df04f41d683ab0752335c0b0867b18f615d43e888010e7632bc07a4173827a05cc5938ce1187e2ca40b0886e82e704f444a8161069a0eb41d583a9026e226c33d85750fa21f4c3eb87d91002200c3f087c30e761d343c287b70e5a0be42318cfb04da0fac6028d3b01e6300404481730175226e58d8b1718720adc64f4895827a0eac6078cd702c219ec63d804d0ae9122607d80910696122426a8e76891304f40b0848890df0adc652448987862e345a28a6914ca0adc5bb434b812203ec1a5848907860ea403c8071042622546708d6710de1db440187b31a7a225e33b8e8b1ae122561d583a907a612ac26d88930aea1f4c3eb88030fc21db43db846110de335a449c6750cf635a2437c34d047512261a5809101f60f0c1d6848919c2359c61f80510e5e1e243dd88930cee21bc26d8d7091270ea469e486f878619dc6fe8d7089130d2c07d83c310de0eac1d4857509121f5c6078c390fc21edc69e486f878619ec5f7434b81220d2c2238e3709aa129403c83d700e2309c1a184790f9f1bdc6e0434b81f60f0c5fc80fb07860d2c5a284898756349a1a5c09109aa111c251866b08f219d471b84a501f60f0c1178e9917f9024607d80911505087e0ac81ba83730d3c17a40918122387407d83c1077608bc1d683ab075206e409e8159029e35546498af31a9a19ec2ba8e350fa106e60488e1d00ea03ec1e083bb1cda01b40388017042634940dc83ab1aaa35346498d010cf612220dcc0fb0776024470e83c31c7e06e410f41c98696353c33b81c8843f03ec1dd8e1d012201d403680171a4a01c41098e6d075608ec3b688030fa6087c1a58574843f087c296cb0519290d2e33a867b0376354a0dcce1d012201d403680171a4a01c411580fb077600ec01e83c307820d3c0dc81c8837701b401d84df0d7239d462f41b986960d3c16f8213045e0eac0dc81bb0ae90726036803b160e357426f86b918be129c227841083770d3c1a487d110021d6c0e4876b154a2a9c0dd8c9883932b5c6838ad503770a9c26f86b90bae192438941b985da0bc443a8897111608242d485a7037206ec44d889510de224c31c86b303921f3c2964e3f80ea01b400b8d2500e2084c73683ab1ab6354464b867b0aea1f44400875b0ed6341270ec09101f60f041dd8e1d027a05640a78c93185e0eb41d480510e4a38d6400873b01ea0b446804e258336065c16283769c3b03ec1dd8eb307820eb41d58b3d17c62f9470e8e2717c138761d683ab1cb22fa46acc6751c49332e2eb8710991b19ac4cb4c6d87862f9a589c3df0c29024607d809115052c06733857495070eec5e4409181f60f041dd809117c51ab629181c0872f2c14156c3ad07522c4a048c0fb012227da10fc3ad0756084c11d8d030eda1d740f64091843e0e5c07d82ad0d5a058409e83bb07562a0c58085750fa21f4c3eb880110061f8439d876d0f0a024260ccb6f05a22eaa048c34d077608ec11e8a4f01222dba580c34d045e0eb41d4866b0cea19ec6a98c91127603d439d88010e96175c65484ab02f12a0e1a683c307760eb41d583a91aa2325c33d85750fa21f4c3eb880110061f8439d874d0f0a1edc58080f305f2118c016808904da0fac05e817381b205ca356c34d07562a0c22986ad0aea1f4c3eb88030fc21db43c2823b05ea2c3610982cf15ff01cc00e810695070d341e183bb07560ea4541834d0756354464b867b0aea1f5c3f087851d520bd2541c6ad0aea1f4c3eb88030fc21db43c287b705ea24ec23084cb15fa12ac5414afd99320b446834a83869a1ae425283b70476084c747493b99220b4467f46ad877619ec5f045ab803e06fa156cc1901f5087e1cb80fb07820eec1d683ab043e35346178e271aa9087e07d83bb072e16ac1a683c3045e0ab407d83bb072e16ac1a683c307560ea410f813d02c2) (ReplayFast.packedGroup 6 0x26a42e48bda9507013453fceb3056d27b666685c719a10e5e1cb8c94931b31d465582d1055a08d44c6499d85a226724d4ccbd190e33dc1a6889a912f225c69985cb1a91225e2e385c91a6d1bce35c8e5900ce16ca15bc2b71a660efc6a342b78b7a172469a40fb88a60584379404d809a03ec15b83c117991c064018726856f024415b80fb009a26a438088958bb2393a449cae715d20a9a380c0790e020f0c03c8d291a5608bc65c83d309b60dec69685ff0fb30d5433988a4869713541e942b7809a024407d822f069601f444a82b718e50d2e4d4804d012203ec11789ed0696301c60d8c1d0fb20dec2ff8c2106aa19cc44947d989b6225a1a5c0fb012201344d487d913da17641a548979c8230ac44b47d9979e08bc1d683ab00a21cb43e187d90aea2a0c26d83cf06f629fc7428aa586aa2f4a541cea313d929fe65d8673196d27b61e183ab1a56307c6948cfb0e5a1f0c3ec85750ce634b44d5c4db1bf926a607d8091009a1354751889587862f42437c2671aed1f4e223847a8e8f1acc3a381488f6f0fac2d046f382020e5600e806c80a7053c726404d8122013403e80fb07860f04117839500a633143798d610f6e314c647810b1ada328c1a786770fa601c409e82ad05a2343a3e9c213190a343a3dbc3c11ac201f41178c8f0bfe35b433b820d00fa220a379c3c10786014c662807d045e1bcc629810b191e1edc03e8cb48f9f198c36247b7895606044ae80711aca326c109834f0cea321468447858cf615d2379c3c10786014c66286f317d62fdc261895c8de7177403e834b845e31ca029c07d075a0eac1d48d6b198a358c33d85750fae1f643f087c30f6e1cb423183eb069630f402985a1804a0e221a5cdb107e631c215bc4dd00fa0564038822b091238941a5806d007600f400b801d056e16a42298da50272190c6f086f3033a374405e448980fa1602234cda104750e56048878300990d2e03e815900e213742238cc307ae129471b82b706861f3a026c395009a024407d83c3078208bc234834d091201e42d08d6b0696396c276434b9ac20f5c2ee837b0bfe0d2c6b645a18122122403c80fb07820f0c026839508d208bc2d084ab12ba358c72d837b0bfe1e122d0c07908d208bc2d0837b0bfe0d344cf8785869a26ac6b245a180f20f5c2ee85a11ac5122607d83c1009a0e542448bf3095625745f5448981f60f041e1804d072a024475184888b4b1aec11585b28b4313144ae4489875a0eac6b18d6b1c4e30f2234ccd319ba336c4ae84ab08d201e41eb85dd0986337a234c3ab075a389c6064395809a024407d85a107820f0c11784e106f621bc2448c530256046423a8469072a336c637834d0fa50e5603c83c1072a17643c2439599be16941a78675027a0e544fd448987820f0c11784e106f621bc2448b8890df13841d58cdd1ad635bc1a686750aea1f643e1872d19f630f403c8daf18e21f4e06e8e4a8eb70b1453f80e48b4b0eac6238c7719be34ec33a8ae485c7099c19e82e28b43024407d804d07820f0c7518d6b0b4239dc61e45a1875633ec39687c30fb215d433a8dfd1add0e4e2ec89fa869719dc552417387261a92026c34b012201340b980fb045e01e42c0837b0bfe16842d2816502c212643ad834d112a21bc33a867b0fa525761d583a90cf62c023e9c07905be25723adc0790b021d6a2d2c0790b0217fc117837b00e208ac3ad834d0fa61694437cbfb0cee2fb22d2c6750b491f4e4fd8d1f092622522d2c34d0b021e142d283b908a6124c16f895d0cf622523c2c34d11411d6e5c584ab07560ea443785750fae1f843db8461170d16861a5809102e6013403c8581045e0dec2d0875b02ca05844d4834d00f216042ff82df13da1e1433b8c9d0fa6342a4f6c34d1a261f4c65349a9845e02440b9804d06961d6c2d080790b0217fc1bd89a8935719d445249a982c205941a680790b020b7c4d486750f0926a61a6895d133f19ec452495d869a343465087d385a2223a3adc0790eb60f5a2d0c09102e6013403c834b0b0217fc117837b0b420d3c3e98cd50cee130c4f9489b85a20ab23e9c34f00f208bc2c0837b10de22923c2c07911491d6e03882b700da16a4227803b1ce2129a2d0c07907ae16041d683ab07523364671867b0aea1f44400873b0eb6168409e816118fa03d41688cb08b4301c415b821308a632c43b58c7c8b03136c70143938c0610421a5c09109aa111c0268173045e01e41eb85dd06f60adc0b1834b07260d341dc85a30aca12846f084790d3e188c5fd88a7113a1b5c4514393888e135403c83d7056e058c0b0813d0bba36bc6248ce318f20d3c69d873b1002168c3c084a1195a378416884790cd60bd21a5c173009a111c04884d500f20f5c15b8163045e17741d5834b069a347c0378017003e01741dc85a30aca12841048de108f219ac34f85810aea18bc0e087d303ae200c3b6823c869705cc02684470122135403c83d7056e058c0b0813d045e17746d783ab06960d3c33a85750fa61f5c40187e10eda1e1417c826d1a3e01bc00b801f00ba0ee42d182090aca12846f084790b0238640e0434b87562afc5608c7d189a34ec39d88010fa232342ba42b780e216a4252417f89961182026c17f009a05cc04882b7069a024407d822f0696058409b8e411d290d2e11789ab06f60d2c1c98e85079e)) (q (ReplayFast.packedGroup 6 0x52399c63d1bdd1c9e1f38e048de718fc6e046c18c7e1b02173c26705cd0b9613382e48d9318fc36446c38c7e1b0a363c63f0d8d0276135809c8503099414045398c8214e20d6c26903591036321840c881f190c20744138c86104a378c7e10f811a06022808d1bcd191601b8e528b5b00dc1fd8529071d072622581c88b4b0fac1c4452d8fee1ccc052442580f6053c351819b003a02641af836d00d6104611082a687931f0c3f143ad8a2a148430a4397808a155c706437f8d56167a170c44709b23852162c8030e4e013a15bc0811b69031633d8460809b03140268bc8838b0a242fd87ed0ef1013602683bb0b92348a0dec1c5003606f2156c03d045201ba10fc3e108b105ce0ae82a6818b031402681731d720134062817317a907262248614831f34c41e083c31aad05ce1dd83bd0b923502062c04d018a05cc0ac818f112e0eec1e18681043e17fc0e48071045601b400b822f1106083469282df11322bf42e3852c843f01340b98159031e225c1dd80c500e20f0c34081bb888e136440a84a4831f03140b9815900da00ec01e8071009a063c10f81bb09be01342db82b707862c2458583631bd2137c1b1819d0d7a1adc1538e3d05920b3435286010c5635cc2a3421f82b23964170418f82e6031402683bb043e0ada0b9c04d02e6225c1dd83c30d0227b41a6822f06f60314156818f058a27b41a6822f06f60dfc0b080fb02323a5a1bfc34d088e08bc43b8867041a391c252813d072d063e1dd83c30d0227b41a6822f06f6063c162c5ff1149063e4f6834d0de6063a156c04d02e6225c1dd83c30d0227b4117837b018a2a9c2d68447055a0b140b0807100da12a471b822b007610443058e9c858b0eec1e18681154e16b4223834d114e0ee43678565161e2bf4172888e855b0eec55385ad088e0f0c340818f093619ac3228ab4831f111c40a807082e701341e481730752063c09e816106fe12ac162834d075a2adc15643ad869a0eb41d484250b4a0b4407a873b10021d2c0bc45a5992219ec64a44259a0619ec67f42c5926a0b121bfc04d018a0f2454185b7031e04f40b28161045e32a43358173058a0d3415682df06fd0f2e710857686ff131460c8890855b324449d82ac858b0eb41d48cab113631d411a8c88831f063c02685b715061ae41e48173018a08bc16284ab06fe0d345ea8ae50f650dfe65e89350edd0b160368017003a01c411586b919521294229845100b61d8c1bf813506ea0b1415d80bc831f05cc062822f041a063c0b0813710c5063e54186b90b2605cc36580c5045e0f2c1a6818e8797031454186b9045e08341e48173126a220c49e84ab08490b8663682b6831f120c1068863026e0584038822b05c105ce0b983cb1cb204f4117804d0b6e135c654866b02c2063c06281650b4a1bc4560889a8de30eb41d58235069a1bc46558ec303da1cbe38f87408b4b0b7c117820d0b4a218c43b887d08ee0dd41628879084e213a2d2c34d10ea32ac1688c748797063c0b98c6c85c709bc679418f82e6135c02685b7045e0adc72c8ca9027a058433589a882e7135c062804d077617241e582b71cb205940b08cfd05be322c1688890818b013411782e302e601d406285ff112e0eec2d68aa7031e083449f8189135d063e1dd834f17d103160b9807502b205a41718483009a16dc11786cb09be267439783c318da1ae473283b708a6114410685a505be1d8c0c4818f123a25044658931018a0ca431c87468ec71c446a587128e5f05642db83ad056e308c62e86b91cca0144229872f0e5a33dc64382350f861d8c3b5499d82e6137c03a8159009a16dc11783bb0b920f2c15b8e65076e114c1068cfd0b4a0b7c4ce8c8a82e70b8c026822f02e6225c1dd89ed069a16b4553837b0bfe26bc043805512d12a9e33b867b1ab916b66a785c71aa505ce55386b902e612ac2d683bb05c60ea45728ae70ede04f40b0889b15ae2ade0bc87eb08c1226e655889b18e91dbe57383bb0f661dba39ec8030e791ece1dd83a915ae11843dc87b30f86200c3c3874d05ea05ec1678c1901ba114c083809516ad1dbe1d48ab7199211843dc87c30f0e0bd41678cab05a231d422981070ede12a2573c3bb069a2e12572c3bb15ae19ec5f24ad787762f8249ec3ad075233246ce8c0a926b333433d8cc882e72a9c35c82e3009a16dc1178ca9126a058c03385b30b6a0edc2b2864102e6128249ac04d05c62a9c11785b719521ae425284a7076e113c22886430b4a1a94311871306ea0a442084425894a114c228820d026e1a941bf8939126a188c212893c954f3acc2d647eb8fd61eca53fc54d0a9613dc29c45ad85c60f2462e8d2f19f216b24c6c74d02f51cbe1db84530b66321c1098c8519ed16b665e83a9184633ec39787890f7634f21e4c3c900990b8e026844705c6056426c8e37094a263444b83bb07861a0453f8b030b5929fe026889707760f0c3408447094a38dc2e38b0f0b5b265c1dc8dcd0b5a18b4315807313ef005c1c7498d888e0b8c0268c5f14fd0b8e02682e3112e0eec4fb85c717d11bce09e8161072f1bcc2e383968de7326457e82ac8d03376c6af42e39d22111c02685b7045e135c54186b91cb232a437984a1027a0584033866b0d161a041718aa707762634560cb6f069a3064156498d8c862acc4c68e5100aa0f7c23d4aa7809a) (ReplayFast.packedGroup 6 0x19ec701c44108c1380621d83bd0e8d33260248cc89bdf0d041164de980f2016a6f3c12f03f2017a6eec36704b1376e08786a29ba3110449d4dcf87e6225a6e0c7430f7536d60a7806c9b5337d41e64da58aae07ba6cec4530205363e0118e1f039e0a9a1ccc65b0cba0ee2166c2cd01d50cbe19783989b13005c00f81c29aef08ac0ab80709ae708640f64125824a11ea6b8c4e307ad35be01f806e9adb193c1cc46f78dee0d0c2d486f29ad7168c36146598cb21b126b4c5e507a1318621d8c609acf111c1dc4d658052013a6b1c6b90b6935860fa80609abf0d143644d5d88f6120421c866b1ab31c6c7374d55805e36a26a9ce0709420d143614c018bb63002212c10f0849353e22384a29a970edc2c54d49821e113423d47598f321d626a3c3b708f5350e01d836086b318dc6e78358927b135c49e4d41805a04ac0304d3f8802380269ec44d020934ee220845e9a6f365c22e4d358212054c6db45478c7a151a61dc5910b16196c61d4d318a3a3ad2697c51d15ad34b60ac806c994b225c21d8ca49a5705640cd4d298a460e3a693c21300e1348e2b0855f07f60fd430a4d1f811a11043904d138d1e11e23bbc5270eed34463c781068367068c0d94d0f9bea013a686c1590f65342e0ac84a489ef13dc1cf4d0989ae11f2683c439020933f62ae85b299f711fc32d856699f30fd42074c7d842631f266fc21919bd338e06c80bc99c3101c2464cdf808e155c3cf87430eca337a60ec3c31839058e0b1806c99bf32e40794cdd88a2113c28d4cdb8aae15cc66cce0b0e75335627d81cf0359334e22883b899a3155c38d4cc98aae1d1a661c55703d532ee082833d020132e600781ea996f19cc2658464996b0ac431b4cb1854208b2657c6ab11b919960468c78867f199419f86c2995b07f402e4cab87be100a654c45708aa146a644c07702c2114c0368071077200741118c89020d329e03b87ae994b365c1da41d183a213fc0d64ca381aa104a650c5511b11218e2208c79096635fc4314c9f878a1c6a208c06d082201ba39cc7390f7508a6114822b054d32761fb8c3e993701cc64cc16302ca0a9a208c341082132362918e0887cf0f9c7384ab789662ada645c115012a0412644c6671d353216223847898fb04f403943e9812e10241f44c7b8efe17ea63cc143088603ca63bc55903d531d601d803d054d31ce01b845708aa14a41c7417382be05ca3bbc1f703791d5e61f83b883bb1ddc3ab81dc98e3155c0f78d8300a131be0448c6d87e63a9262ec08d0149314e34a83ff08fd31362ae8d92867b0cf43c74ae78a4e2b9a169c5271d69071616982d503893126101802f00c11a9e353872a988f1a3c6c64c078c52301a61fc5611877157c30a4c398cd61172615ce790f3d308601f839f0a6614741c383f507f6307e0e486150ac20ee260ec5590e8d306e01a838a981b1d1c3df4c078582192a060c021037d02ee0608019017530160a78072980301ec3d98227055a055c0aa8e0f03be0db412d4b298b121a540e483b8964f053c4034ae78aba07dc5734b218d1e162258ec0290346013c6c1864696371c0402842bd8a3a36b2140c2bd0c6a0a0258bc081161f07f46d54b07806e149c1c74b059582081a580c6590d912bf619f86650d91146e28d8ddc95e701b401d82a6958300dc5604ae987be103a573c5d50b152b9639f83b495af15742e7858a9583149c1c54ab78876117a44bc43b112d2ad673c804e954f1c940274a838a3e162a4fbc62d0d4127b61f580a49353179c28e858a933b00b405f43e387c6027249ec6b909411c76705871c81a7033c06980229277023407949359caa082244dc1a303d5226629a839a912f12b422f48918ce6171c2ba47218aae068c390879e90f314146d6486780ea36d240ac81503d5218e3d8845e902b1d943cf45178356145a406c9f71b09201e0848db690071c94028480184463a6a3ffc03f042601ca3fbc1a900451fd622080f48fe715d43f8c3b308c114a628c85290c291fbe2298e648fdb1ae438847e987e6117a3f0cd7f08821f8407947e39afe110407b87e180221c6a3e5c08d01ed1f2603d87c7844e01ba3e1c5350b611f06221863a8f7b038407182a68a2f145c29885028f6701ec3d7c22700e11eb601f80728f5712943d4c665067e3a6a3cec03f1b091ad6295839e8d6300fc0364681808a383231dc0270d0107a602481e883df01240f7452f8c7614ba0f8c04903e107b602481ec8c8f01246c746378c6e191a31cc6390d611ace31c86b28d5f18e435a43998c721aba138c381073103c602380f081ef011c07b40f5808e03d2079c04701e50986130827080a3011402840538212014a3c7c2671a7d063e0c787898776350a3bfc78f0efd1d263c787488ef31ffc3bc42898ffe0a22390c7890e411d963c487648e871e243a147398f121ce23a3c8030e8d1dae3e3876a8f371fa43e547938fd21e4a3ccc8070f91111640684448ecf20343b347878f861e1a1eec7e107b91c663fb87188f2f1fdc3d5471b90021c6a38bc8010e2d1e5640087bc8bf71fd42fd477b8fe617ea3bcc7ef0bf51dbe3f885fa888b1eb4222476b8f5e11121eec7a907b90ed63cd83b48ec71e641da47478f2e0ed239dc79d07691c6e3ca83b485131dec14440158e360052390c72100291c7638e80148e331c6400a47178e2e)))) (q (q (ReplayFast.packedGroup 6 0x58e01d816295ff058457f4fc386ce0c7a7e0c3b70b19104601e84109f7f01ec01f86b102aa10427dec6410c8600fc1d04fbb829e040a2bdc5910af6163a0abc07b0446055c0354fb9888210ec5b94fb7877e0eec5ee4fb586da079412e4fb382ae077a604c3bb18113ec60fd8faf8d361642263cb8f098e2e1a78bc1fb1e2d31de0d18c769f5b16241db84789f572d5c5b7866517c53ea61de8fa788861c6a64fc43b0ab2327a7d2c5e71d853e8e220843b19253e86221814301e93e7e135826702093e761df8b5e9f370584036824100e53e661f58c589f2f043c0a783950d453e5604a8113006609e405f4edb897a3b6a7c9c3b70b1d3e463d18edc9f1f365c6304f8d9b52013a7c5c15900e1383e04a810695e7383c5794f89807e0e7a7c3c64301aa0a9a7c2c6910cb1151e32085469f07047c3de81949f031a6c0938df886ff0f141bf4f7f8d562212798c27903791f8602387e0984f1ac46134f239ba63cc21acc23706b130760248c1c9c4f0114713477385621dca0a6c4410299056e26f815a8763004c1d843dd87060f72740c5011edd349603a8d24864b0c9479147ef89ca3a02166c0cd05990c1e0a987ee82cb05941a1807284ff0c1c13f4f7d80620e2205ac2bf01693dee0668de08a2f158c28b47278c861c9a463c55903dd229e46288a70dc6231a7bcc44d021e11f27bbc35504753dd62de859c9ee710ec2464f71827a041a7b7c6670acd375e6eb85ae9edb111c26c847a80c300c40304e4d822a39327b5c4e107a13da6225851a9ecf113408d847e82a3043416d815101fd3d960a98453021a04027b1c43b1c193d8626a83d69ebf3d6c77f4f5d899e3b5c7adcb1b0f453d6600e80b89eaf133c7784f55826a36ca7a9c2091b553b261df85bb0aa23b227a8c1df04b93d3e21d8460900b1c8c33fc8050cfd3d36101858e9e9701dc3e34f4982223482042c0850be60f5272ec3f508ce39727a3c38108760f0438d4f4588ae01c44008f329e8714141c34d3588a634d27a0c3eb1c193cfe03d8eb69e7b17b479dc07f07a93ce623383b89e6f00b40304f3589aa0f42795c3df081932d621d8c9e8ee73cac3b98cb49d9f12bc71987b11d9d3cce04a80fe8fef010c3fb408389ce020c1eb4f318d8e371c19c831a9e5f194c33f461b8e5a013a1acc2b30c361bac1ac4f2d8c3218da139c62104e53cae30d826084ff0aec317827e8dfb1bf41638d8c8e3b155c0d1871d0ae53ca60938f1c9e4f194c16c4f2586861b1a791c6d30c73193c31c4f21867616ca68fc02b1a3d07b66cf8d7f03da07a41d9800f01ed35e66bc81b49e3f13640cc4de3888203cc6f180509e3b1a4c23e4629811a02a2160c2c10c5209fa78dce890e553c662f586910b19330666085749e2f1a6c2c64da19b4201420adc6bd02b6129278ac44105a205343978d729e270c241bd4f11896a0f32670c43b19c13c3e25584a49e1b04bc77d4f0b8346191a34cc6990c293c162238f049e1303fc03882db04593c1e01f80229e0b13542524f0382220dba77dc02f1df53c067288d669dff13241e64efd805e07fc02e4efb83fe018273ece7d1ba13be601e822c9ae715646b94ef7807e1ac41ce813d080a123277ac2bf04f93bce01f80d507393bc606e81749ddf06b40114eed8ab2068c2ce87e503d53bae11380771add1f8e02382d10ab21f8a774c0f102d60bca2d5c0170b551f963b287e49b47368c0284ee7888218ea1d8c3af00220ec40a682d11dcb1d0438f81ee829b0b4407b4099813205340804ee382263482770cd9900a13b7e6d48df28317062c0c086b09dbb12bc76dc3bd07993b6633d85511c5914be27a852e9daf0efc2dd83cc9dab17941ea43b5808e155c16883b50e761cfc38f80f7001e369202fc20500bd08f61a6823c9da702146aa4ed189663b3e21d80c49d9b04f46934ecb8b92155c764c3cd198215ca2bdc3b70af611fa3a6c2c50e993a661aa8e989d8f1a6c0984d6b8cc235aa0cec06d033a00ec01e83629d8b03542074ec38a3e1642760c51d070d3afe2308ab5956a1eea75ec4db0bd20f42703ce07009d3aee31684029d7301d475bc1590d613ace29381bc9d531a442c8436586ca078412e4d13888e135c6894c599c0e01424f4c161020d27964f28429084627c2497c26f125d27964f2842f13d1095612a8c5892af255c4af82eb12993a96018838e817b008400d80bc9d3b271421689b49d3313440bd4e9784de233274ac03f07393a460668e709d1f094c1bd4e8d88e218b434e449b89363a1e1a286c6816704bc03040ad816602b40114e6f8a52382266dc931125e0bac49949a1811a009c73280f693330994497899905de24fa4ccc2671261264613382651cdd0a0e14189af13320bac4d042838506266c177899285070bb417889908197012466d40b5816a0a0a063c0cb018e008a742c12107fa00d405f45a78b4e0e7a4cec26504d62672740c1270d261202737c12706d61a4c18c4e6781a2008a732c73f0e56013a141c635050532d630d8cb49ca71df44024e4b8c8218fc2d74e4780820e7a720c7011be538fe01980b68127024c05b4e3d80a21cb43958d9708be382c71bc3eb1bed38d61f98e0c9c6715441df871a9c6317241e64df79bee15ca712c6b91c6138762de85749c33047c1b581989c2b11040794e0d9be6381e6cc845e9c0b) (q (ReplayFast.packedGroup 6 0x14742f38ea909e623c2586cb0d17c93ec60a187c09c9b07ec28e8e4c961b2d5c5c28a4d14a2039c06e851d0bce0e1c7d883fb07ea2f241428c3f04de233423b85888ed72cf45ab8045070237cc392900f0ed627b621c8b57167a37cc396871f0e4a15440228be1196a11045f18b6f02c22eac3bdc1a31fd62c346d2476b88b601141c08b57170a37cc392900f08721ca474f872d1c1615440148a4b149e0f0c07380dd21162f243bd8483211e2fa42dc90010d0219c432885050a0e1dac4f68386a11f1a4c26b8479208a0fac62e8b6e8ef72d5c06e838107221dec5f1908d8236101c4698ca30e4e1a8a845cdf30e523a7c014826f014602ac00783eb1e8635e2774c4d30b7e0f323b0c08d05a21c643af88c68e7f379c08c8bc916de09bc04682d1118e1d7c3b08e9f0e7e3a2477480a2a1072eac02283c307021564027872d0e4a1c7c38d88c708721104167908316dd42265f08b3d170a2d5c5e4813b04de3594394872b1d3e365c0548ab7011202345f18b6f08a60584080487390e63bd4427508782c2383a842c21318ed420e04a8ff0a1030b44463507f888205fa68fc0491a3d076e15c81daa0f719ec2324f4f993e1ec47a745978c5e0a120f5c59703d5399683d866494f337cc53c872a89230f0c35584b7080e12421dac44107620ed22cac443028601141e28e65009e004439287010f2a3ea43d1848f0b2a3b6a83ec08d014541ee7ea87c58e861f124bbc7e10f6124ee09e893a929f25dc49681b1129d028e015826f014503360668412918f068c4635079899e3b5a772c44305a2068c2ac8ee50f9541de13781b49af309bc6bc804e80b307e402c4d8f8446363a53ccd971b9d29de53c8a77054d41d63558a0aa0e71cf43df848e9fa70f147e94c3d877e0ef461e4dd98c06376212ec1fb04b941c60838101021a3a6a12ec5eb04b9247624c840e8d331a4c82246898d121a62242c939123a121449b43f787ee025c05c506f81e203d400783b303dd41b6220846283a7363c0e982a6804306f40608d4b004141a61689068a0d7188c350506987520eac833c0f7001e07ba34bc1fb0b221a5c61d419f823e0d9c0cf50658cee3182831cfb11d361e3c2b085889d5307ec7545061876e11fa3e9c4d50fa5417e2698bf09f5f365c7014e4d8bce3eba2bdc69b0af536de0898db68a97190431e854a84bb0da412e436582c201b212cc36504b20a9a19ece4d19160cf408a505d86d2095a82dc14f020d41662b383b8a0af10e40835055993e2a9a829c6752001414614d8538a09f14d444c8e470b5e375c207860b0d8916d6339900085fb18fc2da402185fa041200dc021003602fa826c5b90aa219d471650018b724002798c1f31e611aee1b386ba844b18f431f87128193067c064819a808717c429a80431c8e08940ef504b8aa216ec2ba50498aa216ec2b940438be2010a35dc1f304b9010e29a8d850a96391c0218649054e089611286bb0b69411e16881ed154d3ff62708eac9fc3050c7f0417f8ce605fa63ccc7902863ff2822c44d023611f271fc2791c7d3e862708dfc822b04547d04c8589aa3212821d02d154d41061e28fd49fdf12e47f74f4f89663d3a81fc2d103d92bfe2298afea07b082c43e503b84263faa240c12109013eee087844d1f7540e63398e2c9f4f0f047d3417382e61eb2732ce6518f140de1aa817aa06b06ac0114f778b8e3dda819c44d020d40961df90248ed7023c046876aa063049c240502f807e0e7c80fcd6f03aa37ba692d01f1a4940b61e28fa6a0570b446b95029859e19ac18c502782b201ca812c5510b39408e7108578a043101409e8f72a03f005c03a8db4832b01b400e80b705760652254ce71095140762ac8bb0a037190c31f84a6a03308642ac81a310291d1e22187470fb933460248cd09cb3056472c46f98df21bca6edc14f1bb5405e105831ea02b1c9c1d04377866a0dda809c335045940462a88cb49b4f2ba46d347eb8cf61faa7ffc5bd1ffd39fe0a18e7f0cc9403e2a883c30e352b962a883c30e8d1dee5f18b6f15ca3eaa363c3390d8d1dae3b5877aa01b0ee4805c66705c9369e39380bf01720afc6d34c9f8092327a804c34d1ffd401e0eb81c0a00b0b444aa4ff5808e3fd2801c4af171134262238d08a00315442ba47f38cf61fca7ffc21904753ff60ba808919c53fee38f8fea9ff3011c2218c0d1fa93fde18781c09feb11047194cb1853a32c2767c43b1d9d016609480589c2b1cf470a4ff38b963dda7f8c11302093fbe2038fd49fdb04b423d4feb8aae226a7f4c44107693f9e19d822c9f9715647e54fe5827a1ffa0d9ce0b0aae06cc6c3439582c20e5408341b38e3e1d540d9823311353f8e1098d6e8fd705ec3f584649ab315442de8d5895cb011c2218ae49fc30d5425f81789fbf3d1c3d88ed09fbb011c2208eff1c661e827edceff0fc21e82787c5510f461f7476b859f0d523c3a7eccecb17513f5e08c8fa1889a11fa397c2d11ae61cbc7d04fd58286110c2464fd3808e110c57286649c473b4433d8e229fa337c43b64e3f812a044c71f4fcf823211340814fa7808e3e9a707c4531c1d37be3588def1add3f3608d81029f9708642ce4fc9827a1eb27e3c1111e65322e2268c8a84b3088c038833704b1030600c80c083c3078413b81bc8137041c135809b187d3f1609d8e0f026d) (ReplayFast.packedGroup 6 0x4c0dac2bd1579004e43c805915621724117829505160dd400985750fae365c3ea87530ad21834302826704ca2aec55c86a505062afc5508a9104de3f6c007802b03692a867818aa1088239aa55fc03105160a64132826b00aa2afc05b8a90957f09bc4a84abb8ee62a8435a8a91011a3f6a009c0590b92099c132866b0cf619d41418ab9157e1dcc55080471fba01546848abb10f215cc3e887d51f521d4c0098009036a0bc43444fdd8ee62a8402c85c91b5e2a4404688791fb709bc01585730faa3a7c84e80a89fab00c470f4e2988063df2656c1a3005641da58dc1f902692a760fc80608d6b0ff435a49558f423b5a356c26904ca149c0e1459584d209943564059946228ec134826b00b238ac01f8023006a00dc5128a2b146a37cc396872b099e037438f874f02ea04f43d68213044e28dc63b8a6680b3255451d80770b2a01643e38017195a089c6b78dab03f22a745178a37148a28ac52f8a4107020eec6d78fe914a52a7613383951e062a724aaca3b00ee16541338d551b5607e4445839514b1222e1338265145e28dc51a8a4104de0b44445405984d209ac71483c700b1165651d83c7052a0a64241895502ce165403b8ca70d6201622cac2950532120c0b383c704d209ac5178a25163601642ca803f004a008a58dc443028612f41de82270f5a29147ea8fdb0b661aa42478b1b0f7d3f6e1c0854f1f4e200a7eac5b71edf3d6c1e64f5d881e3a522cac4bd14ce1654512405994ce0164522499d87e6218a4aac955133a294a2d8c2270aba17542d8499d933a38ac134826b007e3bbe01a8022933b09a4135899d1c5238ae1d18a449c5300fc0188022933b289421d84bd1c6a28aa4aac26704d6322c22683a5020e046409e8a25145612f43cbc027009e1cac3a78ef08ee704641d246b5825626721cac45307291a264b482ef12a919b608d83a4891b11cc1d240b781d602da1d2c44d1f3d0c4602a88e6857f170c53341bd9afe053205cc0b9057e02fa082c1fb03c6147c7d283110379030601f8e95073e1c9c29b8eee811f1cfc04786890182041459d85bb077e15447088bd71c4e3bfc5e387a30f423b8c3808b6d0d6a013a082c0c10d12023c39f8b3b0b7615440228bd91db61e8c3808e1117ae19b470040c1807e1a240478e11073e14ac7ae81050182133c59f8b2f0b760efc2a88fdb1fba0e9409e816b0d621eb41d782471079041604786891eba3844082848d16811dae714907a8d131a2439f8bd48d13023c7de8b3d149a1a243b584f917c213147718b6f1f7a293427c8be1088200d401f85ab1d2a0e7c5cc840b0a6e00a4027872d0e56382c6cb85b51c06117c5f4866b07d617c41b48437071a125c29e870c8ed71a242a8859317c60f1401a8a4d007e3ef43b58e95073e2f8420285330a6e1e5c5b780950ee51a265e48689018238445b78be10cf613147708e029c2b39e4028468997c61a2465ace1117c11a2602285511da21ec43dd8cb51cf219b227cc3fd1d6a04b422383e9077211fc27c8688986f1f443d885731c56117a3b9c773004527b628c85668f4f35fc83487e28f2f12cc0a18ff91faa004470a87be85bb025416e8ff08f271a0c21b40c1807e0e7c29985371d2a102c01a8e1f1f7a02540b08f9b004609140d6852301811dce2d581ac8ce332d439244378e2a1c4432486bd054d0ebe21b86b0811f1cfc04783af16aa19c459d43af811e3d741d746b580123fd2338cdf30e021e8c83c43af965a037426783ae8cdb0024027448d967e10ec76b803f073e14ac74a84050b760efc3d287a107921e548128fe5091910de12587ac875f00fc35a83a58b763b5c3d287a70ea20f240ba8fe52049041626484bd186d023e39f8b57167a2f540138df31d2a1ca439584051d3e1e5c6cb808f17c203741f984c508be02ac21b8465075e19ec33989ed0ee5023e5ab873f17aa37cc3948e9f0e4a35fc3968e0b007e0e7c2998e95004e292c52785510ad2164c3228b9901ba422c5e48105088e423c5f485b9200215cc338866d0a0a141c1c383eb014a023c1d287930edd04167d5844d07721c9c08d8f6f0209420e0ba8f730f2a1d2a7a7c505072d326e08d8bc88ed7326c3b54f319b32119239fc05907462e1202cc73f07860e0479880771b5e00b402c8cad1e060e8c5f08bab17922f947f48b6e9e631cfc1d18b3d006a3cc46ea8be49e6315447088be1008a0e0479885050a462e64014804f0e5a1c94705900f1e8e15dc2208be30cf62dbc7718bc89e6338445f08035071a0fac2628f31179216ac5cc802921053cc633d8ee108c9363e21c83b899f700d46ea4c9b806a14742f3838f07f21a5a3b5c12d07fa3ad428a8521039233ec1dc45ab83c6148c79841e180ee06a60168058818300cc0f081bf0b5603040d48d8f19351cfe1d1873f17091d860d180490ec11cfe5ab909b0ed601dc1c0873f17562f846d98dab03fa07e45f28bc9026a19ec6448f4f17c51cfe03b8b9917561cfc6d9509d87d63df284dc76b213301dc6aa509782c201ca3b5c6450ed54256229816109451dae3b583a317313da62248f68a12717c428e8ea8848b01cc122806ca0e7050c332844320e542263358f668ed70e8c3b54b0d897a16523b5c76b161a1dac8448be4a1230b3c0835089967a2f845c28b570052039c06e83f3211207ec5f08b85098a))) (q (q (ReplayFast.packedGroup 6 0x382c6cb87638fe215da313c6271955189616386250e0e192a377c7630dde27c436e8a168ddf1b6c3778a008ec71bac37486d513e91d4e019827903850f8e36688a481f3157c28140cf819e03e405783e28e4301bc1a0806c85af195416b4719899640da017c02f1ac11ad6313864a8d5b1d0c3b290668cdb00dc0f185948ba314ac7e544d3800e191a247c1f703c63aca237c0751b61017e091805e84d309a41358f06874b043c1d2437584ce09940fc8374838307046ea8a5e874f1814309852308063a921bac36706290afe3808d648383297c01b8a35006228940098017004a00d451581c114763594396871f146e068c3238a67057e081c5208d790a0a2b5a15fc55d0062289401b8a350026005c01280351456070451d828b052e079c1328d2f0a3a173c6ff8691062629b42e5894e847b099c135814f021a03fa0e0c7c900f6299c51b8d2d1b6a156452c8a2f1116410c0fd881880c712bc7b1401380c6004c52f405990fe00dc10540138026191451a4013874607040098059045e0f1c0438d6f148907060e082131aca1cb438f8feb146d07060098a2480c70e9c38087a308de0afc1ba81c100c628c402c822f052a0a2c1338265047a0df424785d106321ab4336812d0d6a0f342698ae104322caa35ac3a9077e0eec5af8af715563f2431d46ad847a0e9c38087a308de0afc0e08a310026016411783c70d6a1ab22e8c48f074e1c043d1872b1b2e11bc15f806314620164335869b0d5a39a42e8448f80b208bc14a828b06fa0e9c38087a30e5a1c7c70b846f057e018c518826704ca3fcc5708b2b077e31dc3568acf0d36080418b423d874e178c23782bf038228c40098059045e0f1c38087a3047a123c2e88eff0d6b0efc1dd8af7010e35ba2e8cb1904322b62247c0591462018c0e082bf0e5a11bc38f87010f463b6c24784d7057e28c40098059045e0f1c2678087116908f6117823c891f2c8c56d821918ee263c1008aca88df0afc0e080631462004c02c822f078e099c132855d0d6a1a442e88e5f091e04f43368161074e1cac380874f0f463b6c58a84c902f20d2423783188d6b1c6415f8a3106ea014438087a31db61ad4592871d888e365235ac37500a21cac3a781c11462004c02c822f078e1ad238cc5cf0e3215740e087c28e3328c415f83a70e021e8c35683bb0e561d3c0e0801300b208bc1e38afb0d6b134c1aa8c291cbd1ab61e68eff09a62c7a15fc0590b9629b42db80630d2206d415f448f852a0a6472f85b30d72059a15fc2bf00b111be07e83b8874f01441bac063002601641d385b70b96170c546837515150e9e14a828b0532004c14b8a77146201641d38a8d08de2a2c1df82191dd238ec7f9446f80260f1c02c8295051608bc1d3837d14622a341aa80870b9e22821d3c0130382016411783c70bc608f40098063074e19b453985e3052a0a2c14c829714ee0704518805904322a2c2ae85b30d521ae45448167077a12f40a19073124604b453843a78bc60a54145829900260a5c53b81c11462016411783c7150e132411e8219151615742d986a90d722a241de843b1dba1e843ca8769091d08f604388868383018c518801300b2084c11e81c10cd61a6c23784d31fe61db470b8e830f4a1ab41d38a868d5b0164518821308de36847f9446f80c6070434d86910cd608f45188013151a2c7c26480510e561c046cb87a3074f11841d48efe83830a5c02c822f052a08b42e781c0847b01642e5823d14d90dd634881b4847b018c34885b703830a5c02c822f052a08b40dac55d1bfd03961f68778816f11bc07e813680c70164009822f160a29041e38059002628c4117829505160dd41a6808710ed005601b82010d59004e13482650062004c00a81ff0a46070a00acfd500b2004c00a8205016e28d4031803914a628dc5158a5f0ee6012401585c9145e023401f8a45070221e438e4063802602dc0318a30816f00c4145829904ca09ac09480b680c7004c00a82051faa00e4133826b01ca36cc01f806301fe28dc5178a2b14be29141c083bb1a3d039602c8013002a08147ea8039022e28dc5178a2b14be068c220808d0056155c2e48049099200c46d68c370a0a1c5c1d38eca802b004c7ea8039006201840598a35022e04a401f8a53146e28c451584c9034601240158a2f148a110404683810776005438b87190e42365c3d0876314be118477f854f0cd616dc2c64013948206d402c8013045e0a54145837500621834302834d01ca36ac6d9875304121a9423b8d2881cb0164009834d036a08bc14a828b06ea00c47ea83c7053209941358063007e01343ea86b50412015448f80b700b217241a6828b04d20a6413280e502da12ac1e687a51c2e08f40eb81c10a0a3b2c51b416d919e05b44af46b58c1a1814145829904ce0994030828312fe1a9423a86b5134a03940b688ea8fab0d34306860504ce099456e87d500aa0a0c4cd86a505a21dcc55447d584ce09ac07f900515511d4e1338265111a223c17788a4836b28dc02c8013045e0a541458375148201641a681b5040628d20dac05904063f5411782970516079c0da851d113e269c02a8960836b09940da80630ea6261c02a89288ea7099c132826b0362264c4ee805505a203fc51741b590e206c44464013802606d42ab8aae8027004c72a8aac840700c410186ac8027) (ReplayFast.packedGroup 6 0x1164306826709ea2a2c5398219072a1b2454488890d5617bc54644f580920a5c6f78f6304ce299c5178a53148a0e5402883810ce2296222cc2951eae0a5c116805700e2183430885670772113414c84471cc6059a1d3ce5f0e49060e02b8f570c22183414b8295053201e4116856700de01c41dc80171bd203f41d38e4303050e9e02b8079052a3d5c14b822d00e201bc00b8de901fa18343098459092a0e9a195c32b14890e9e73b805686570e041e18cde8307111c0b34057852e015c145864503cd047627a87cd0f32143a02bcf57149a07042b485f700ae0cac533811d038215441df80130b6e28d4512802b1aca38b439687010cd60f243d18ed7095638ac7c4852b0a7e16646b086a904261c3c3d681831add047600981c10ad20e9a02bca4d00263d5c0e085690bee16dc51d805704ca09ac7428a2a80af0704009811d153e3e7454d855100ae1a945388e27152e3e9c335904b1c2a1f6a352c1c10026099c13286a5152e0dac7d383150cd607fc8258a9515261f446cf8f0a8d4b07042a88a9b0ad2183430282e90cf61e1435287d1038220cc41a8ff51c662a3c21c8f9e80af07042a88a9b0ad2004c30686050f0229c40858123151e1a9454b8047088219ec3c28d590fae20e46cb80570b4a118a3c0c1c100a21c043d18f96823b004c14b829505160a6408e89991482047c575889314f613040288df50f0129064cc811d0656299c0e0801314823e9c335904b0fb639e47d28a871aca2b227d3c26704ca0dac18c4fa58382382c3d28f9789823b5a4ccc1c114a6299c6d6850509823b2208eca6714a607042a8860d0c0a15a417486a5002619ec3c287d11c4e0474195899908de084208ec1c10ad2004c08e810914e63fd441c832b04213dd66cb87e89ec7155c2a88ade9ec3009c71643a780ea36c44338db31b56048c1d382089eaf17643ce8e2b14993d2e0918db29e6f13345e24f2f9b0a005c44c856507120e2c1ef83ac89bb149426e46078c0e100a4e3c6730996271a329c0270ca507362a681cd0a891a9e14d837c88230a8c20846539be61a9c05542d98ca60b647974f078e060dea77bc44d08f1386e25a8e1a9dd70cdc0b34ab98bea2ae2707c13b206604c26f6c67b0ed11df601e806c8cab00f4110806a865f009c76c42d78caa1df46f682d704320cba6b8c4050f891d2e6bf874b1579169e2d3902e9aab15941dc4cdd88763bda630c67318c121e676b87a31be221e482445a7807e169a613c07d1ae11bde26a844700fa05647b08f8b1e0a309c37b8c848cb3375c32c4cd98cc21b02580c07716022c3c5e74b01810a2c0466c8bc696032f2401f8f4b17a216ec03b8d6f04262c045d38d55172a33747764db79ac233762958f8896030efc1dd8bd11dd62f1a4c7c6bd068212923d5c6b10f5601b227dc4fb03591d8e7418df10ec51eae06b84128eaf04a4580429b85360a340f3462b8412017226eccdd0ead128e35687ba87af114c7078db70f550d7626e815900fa058c03883d706ba128c738457d888e3ad41fe898f190a0ee431583990afa1a7a55acab5112d36d603e8db49de300d428d838a92ab38cc4aa4dc19b82373a76dc2131ac11f166e887c51ee53ade09e8f569d670f8482c4ea981ba3172753c22b00e5394e22b845507592c061028f368947182c22785a909490d7625184a708a216a216cce5305b10d6e1a18b00850f0d74143835a9b771b7450c4a1f93fe36ec50f89fc9cd707247534e69807e35bc813808693ff1aa44ff4acb8db22b2a72fc3811f4d30767de8fbe8b2b0e0460e412589b204921bac12306e90cae01b859485af0cac16b43e9889e0fa2581c5eb1d5128160fb8fa487cf035450240d181a20f9a559c0131565098e0e08b02838b098c0e2481580922052723c661077138ee2628c589c3b0fe41d647e989821fa26cdc14f00f61ac2092c447024935e61568d7715e535862dd90249a871e5477b4d298aa20f147ba4cf98702403a2e8c5d11f1133661d18bc899571f1c1568d4298733614614c0171ba92cae2a88cd919412c962f78e4e8737361429a801707360e22591c5511c392c7e2dc855120712c6601a8388962b01e4582cdb307a611cc7be4041802e010467c838887370e6c57bce4715d12b8603e8f96940b12645744909921210d45024add9b3637ca56dcff7037d16a62d483430d852b663098e70959f287c6dd8a21943e28824ffc9ff1b76287c56749ff8daa1b7436789fe94431b9c5104a1f8dd61b6450f4acf8daa1b344fd4a1f8dc6287a565c6cd0dae27ca55fc2990c26103a55ec4b91de12aee21d8e34957301fc1eb42dd88ae0b72558cdcb1be52abe08c81fd00c106f60de87b0955b14147524aab87d630e2554c8791b0d2a861678d7295230f7c1ce49dd9f8a36724d3c2050165266e69183b893270864028835508d1263e26a8fec930f045c07d436f82520dba4bfc6ad0f3d25861b28161072a00f47f38070929f15442de878492470da438848a582c2129244fc01707111fb626f87ec911f3df4446c9811acd222e43c8eca910f0144396872b1c16365c44883b302fd21c626d8eac8b4f35bc2d383d4903301f475b47f18d620f4c24c8e948fab146c2c447c98ba60f5a3e1c5d31c9d1e062e183bf07990b96172866920191dce08b8efa85e70b440f6878105e51da6028872d0e56)) (q (ReplayFast.packedGroup 6 0x2a666a58cba951b173c6ca8f6915192a5e10c800719852a563ee8fca93d3178c59046598f6a3a7c00245118aba36542e7871d13d23da42988589164219642884a938ab2110416886ad04bd0bf632082fc816707e405945b18aba179c2d88e4b0a6227a2547c1fd1a5d24f6223893c951b081c6a549e98aba27a45944a8b827a05846e88b62946f0254777410982123cca0b7c55f077105b60b6816f02d62352461c63116251fe67c4853301810cf603a8f4a81573b7c1d48e0c814f1b4c36c88c2800b02ac00280a6822b0cf434d81148f9f343c51b433f867e1c746e346f5841a23c2379c30b04191b161a181d28c6f1bd437946198f9e391c36242b58c320ad2192c6b70e190ad615a86370ff20c92544c30b1d1d16161898584950f1fe431b4a7f876e354a4d8c127136115ee102857a85730ae4796480783f63c62195c4d7100d097e1c0825e8407080c1954a218dba288253ec3c11fdd280e013904c8df32074644449d8626280a1f2c3e509390ce619c86f894f716ec7874437844a10da53bc4b321050656071819494eb009c82149938b82264a539c04920311e9e6cf87a694e3009c81c4a418a9629fa510c5b7144128de1df8ee8811f05a4047442587022b9204dc3b701350e961d2842482cf12640b34a3583260df2353c44119f10b0e16186a6944718d4142495b88a23552344c2911bd50bc634482eb05e2256a3f4c4410fd1274617f8106938b04340a98d9c8da3157436848a58d2204ea39ac735114a272436a89c4914b1b6c37489d08e6b272c4e686d7138510ce7be8dad07d614148118462884f1cd4213843313710cde22988a4866b0cdc19a8070923b035448e43bb855606c41dd4a0388ea1bfc2c248358a86164223ec44708f9198e1de8f10855f31d40394273855e09ca2fccd6b07710c8616386b48567198c1dc41dd8642071c15981dc8a2315742e785ae8a1b14342fc8510906720d441949e99ed23652281c47f20c2140a4ebc3990d3927560d090068ec31d8483049d388960e6423f419982b206622c6c2010b19273e2ab8e2c8dc7283c50886e313dd26c62728f1c935b36a46b24999809e37d471845038892112c3ea41c980fa3b5200fc44908960eb41c383fb076e07242998503003e0e7a449ca1714321b8c4fa4889806e145e2d685230a2e39ac1c74835906a26bc36689ac906b1b6436989ce9067274c4d886e313a120860948efa8ae30ecc2b8405f80ea017a2bdc12f0af5207608b8a9c893b127476241db838e08cc0ed481b80f6376c0a7801d00d5201e2238f288f9b1c843e3cef302cd1e6601a88071ca60e2a3c6cb27029e042403d8f4486f30c241bc4781889e0ee23b0c3b718a632723a9c72102cd1b462e985b28d3f086477646879a6e1f5a338c5570f0919b6239846d08ee265a309cdab163636ca308c3fb1cb918362f98f3a89a7134c027458f806a0e3c1f484dc8b1b2c1c293840107f21d4c61f81ab0b1e1a1c30a4459a06a18521ddc62105e209821bac0d71ccd0d5e66c8dd30b190cae6248527160e348c23b8f4c862f0fac55642d5887612b4230425f809215641e1879e847b08f418b8a3a847b28ec3368a35147608f4526866d08b2004c0e08375145e013c396871f079201ec16a825f007e35bc3e3839f04260cac7b1852b077e16ec2ce42d587760e040e08569002608f402286110c1a1c9416a8d0d0ace3d8c6c7871a85ab28dc3928381038201142ab8fa914b1097e51d801300f605a40e0804500ae097c1328a2315a6068c02785570e5a1c9438f8feb1b4a084c19382d105aa3e2c5718aef06ce3ea412d881d070a0e0c40d81d705560d5c6bd878d0a121de21bac07b008a099c6cd839506ea053c21c87b300e2063c109804f1ec61cb4392871f0e363fac1c08ad284d7099c135845313d114fe21d84af1d7d13d62608ebe88b300a451a437584ce09ac82d4249827a1f0211ec23d04922a0418bc0571e7509260428a4c847b18143098013144a020415b8db11c51060e4ff8acf1405015e0c1823d09ea015a11ec6d1148a015c2f885690c0a183411e82e90d3e11642f9853f04ce09946b7824904860a0a11ec6d10f02004c338805708b217cc29f85f10ad208f45628ac31ade0d9c1218316847b1b4422c8781077e015c2f9853f0b6e08f45718d6f1f12084c568852b1dd908f6368805708b217cc29f86710f020dd41df8013052a18347ab85f10d8615442b48367047a0c5c1218d6f1f162b4c57d8a7d15462bbc02486ab088635944108c2a8da30e8c3c04375877e004c7ea83751a4a36c4368803907022c0451a8a2b146e28bc01587608f03015c2f98a4c862f1834302826704ca0c5c18a81270d391b460188fd506ea34946d882b704d200e45718aa315322bb45628ad30762347a352c4d902b23982338c66d00ad14fe03b807b011e2aca287c0771b5513d62f3826288b33d5c533432b80f609a46b78adf006e084c7f58acc830717cc02bc0570bca297c0c18a3b00ae3d5c2db860d052e0a541458299045a3d8c19583cf00fa11645458a7714ea08642f786c306fa2a341aa8f7713ae27543b686d11a39116602b832b00fa3d5c51d8a67146e28c410c85ef14da36847bb432b852a3d5c14b822d1bde01c409e845909ea294c51b84411eae28ec1958a6689eb28dc7ab8a3b0306015c14a8297045a) (ReplayFast.packedGroup 6 0x26a42a7850b17dd1b6e12b84bb02161bb436584e900f622d212bce4d057a22f436584ef0b7e042c0fd835709761b6c1a486e70dba219450c892d1186363439982cb122a095c0b580671305230e6078cd719f629e462546db917a1b2c277810b0d9607ec1ab88c30a3a164418686fd0db5230e0fd84bb134922f62df810b02d21bb40858b8d0d9612ec27488bc918300a475f48bd8d96042c0fd835706ce01ec49648b78432265c73d48a3899a3e3241ac1fb0d363f043658479124a0c8436942bb8d960aec50983491ba63c94371883504ad214e1ab89c88d833ef457c42b399b20acc36047e78d960d5c13e89948b3f08642cf47e5932e1f72377c07b183a07ec7da46c787462ee22cfc5590b3e3c2a15dca130d8e27ba13ec27d05820aec37746ed8d961a6c78b812703f60d9c7e18cd9180e060a2cfc7e50b3d1ba66b28d9920c9109e21389428dbf157c29c46d78dde219436b86ed0dbe287236bc8650dde27f436b89f88db7214c37486db12f9063623c818d08fd19a633483b88dab1b5449488bd0dae230236ac8bb116e1b5445a41739f7a05ca375d00b0dd51b6622d87e68b1b056454545138dce228a00ac0150b19104632188c2856b1b6415a4297852e104207cc51301f125261df8a7a83bb08c40ee4411854210421aec81906b922165568cbc8953056425448819102220c3668884928f25c421a88d492873a744784925941e249450848bf917a230436688be8da7284c50886d313dd24b644e88b50dba22ea494c6e90db62312493ccdb179124963668a12914f233c4b18966846708cc4b2892d0462251a119c8a7046a08cc49448a7924a08dc4a146eb8f523c8416f46e38dc6229c50a86eb13e5229e37386e50dc227c2451c6cf0dca27d2178c2f112922544176894a87c7229c05383e31145224e305840e90df13341a2415f82be3a9a1a2c8931596285436989f082172b040854341868a0d042d948658dde36f450786d913dd214e4b886d512e9060e4ff8183143e28843708a0086672a642c8410b857a042a18fc31d051a0ccc6e2831e863b0c7418d82bb1b8919a63348e9a8fcf132426341c78992400a085c10b038e30e45ea47118d9613a2085c10b0ad20704429410b8216071c61c8b968b9f1a4438844f5877a359439287950916101444c410b9872042c0e38bd6821713d40e380291aca1cac6cb85cf021513d60e38b3a821715740858bd91b2615745b68dff088219ac27a47538ea601b23bfc3bd0ecf12bc3e245d584de0fcc06e86528b9b07441d0425d84ba150c38645b18efe3c9a298c2070b210cb6257843b1bca3b720dec08d0379024e1f58530806700cc13c811f01c2024a17cc4b115b903961f880e4837b06f43f442d58882381a127c5911a96344210ec44d1b29071e0e38a8f05f1071e17c8ae705f2071c0fd8d2e838f0e8c59e821d038e01442ae82f90baa37fc3358c4d07461cac6cb8be307460b545f0421d838e157417c85d50a3a37fc226838b070e006423b8cba838f071c1d18b6e838f33ec1d18b3d0b620be409c83a3179217542b48593193a1cb4392871f044e33f44378bab1afe08bc168903f20de25644328931065a173412787e7124e1d9c0e3821c995b00a40138c4e993b013c0148027169916c617c822f047a16c217cc2f907460af459e4c7587462eaa17cc2f913d30e8c5dd42f9993a31d41d180290aba173c28e8d311bfe27a45ab866b0d362fa45e4834f04de013c78d82f8993b0e8c5608b9898eb33ec63a4c89873234fa63acc7507462f8263acc8918ea37cc3958d970b9e15746ff83b90cd610e465f4c8987462d5a63acc7d0b9e15746ca851d1d4a0f8463a4c7d87462cf263ac51d1bfe3aec7524c539e6237ca624c355099627ba541c355047631f40bc45178bb6145a28cc55d04022a0a28bc22f047a00dc0f185230a8e145a16ec095045e08f401b81f304f20b7481a85191b11074e0e982ae988713ac4354a95952a265e380875d09a506e633a81b885bb0b7469f8f9487ff0ffc64e493d888e24f426b86930c86265a615cd3f071130061fa8b069013111c4cd48058ac2334a3cdc5e31d851de634f8b348edf01ec695467d89be067232bcf471005187e0fd8ddc821712bc21d810a85df0bbc31088048a43176c290455b87fa1fba290c22705fa3002285ce011f210fbe1c48521071507a60d1802903d2226c32b83b30ab63afc22f861f07de1de43b788090f3619f42858cac9653050c7734b1b8dce05ea555c2cf0112415a085c51d1bfe2aac1c34081821602046d94125911a0492589c0770c252bee2a7878495df132455646338c663a92576c07515d70cf47a94a9f8cf62f4a546c5df1ac5233608b8e488ae315c418bc31720f515c633d85710189214e2ae85cf0b6236547258a8d1ed22a7a288c55d0b9e392c2884311919a0c444294ae588e63a92571c34d1bf50bce10c82f286a32a945e28351176d1d862bf876095bf1f941bf45c58b8a19cc6608efe95a7155c5674ad187f20b741d64acf8cf600c47be838b07d614141e5907a959b039c06e88d695933df41f58d3a958b12947c384a095870864661453184de001207cc53101f12a961a68aa495673c2c5d64aad87462e0a290c5210a2a39aa551cf5b1c612a7e34d8588953b07cc82e46198052009c621449f893e186254dc2011d85))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac7be8f2b137622bc02a896a846f191411b44bb887638ea11bcb3d097608dc02c8be914a229342788be1003e09342de839b17cd13c65cc8d650e4a1e5439683c9095a3a547c4879d080a14ac5f38d29078a084c7e48f728977016459e808709763844656804f0e4a1cac6bf874f01ce2e145ab8fab097203745718c9b109512ee275808717322f845c28d65097210ec53c8e3b0e4a1cac43e886b16ae0fac6bf874f04220c3c089803518f22dba11bc645046d0e7e3358f78846f016411b8b3d17aa2e640228d6500521c942478be1073e3ad2247c4bb1e8d08de5f4823700b22cf45ea8b9916ae01146b28a790e4a2f8424783fb09e210e422189b116de2f241088285021e24ba278c3c107021c6c25dc5571755123e2728b3d1a921fbc5b78bc9088630644d0439f9aca1cb428281b3175508de02c8087170a08dc291839f1c2213ac25c881f116a22cc2b58be1167a195c5ea439f81ce148c01b838f1e562f545ab840701ba216211bc059170a021c11b84b308b613ac81e4237996a021c02c80e7170a2d5c06e82371e5621642038bd4846f021c02c8b8516ae039c1cf838717d2123c2a184b901ba216c4268707046e2152247c48f16ae0374214885e891f22ac21a8856873f039c454842b10b90d7e2b28c2a85c720a421a8846847f243421a8a0880b32efc5f9823f00b2219c17142eb932226c41b58225003d0b8e5f18059047e0e8c5ec8fbd0c8a3a5455f801f17ee1724126c4e5136208444e1824d084626da126c4e5136208444e18431083623cc6df89bc847f08fc126805884ff14d457b889884af00c41348dad1efa3a5428a80ed0821093603a8dab067a24d211fcbf3047e2f8c02c879d1d2a3ef412b8b41049a2fd212bcabf0a4638241ef8253881e0a4414e815519620aba126c3bf049a13045f5424d8b9226b45ce423f847e2f8a0ebc4eb1c3622d202ccbe300b208fc060c03f073e14cc3228031018101665f180590746345c01f8d85010e40ba02ccbf317c6075c02c40419b0a010444c423f87462f620ebc1d7010e0e8c8178bd883b7191406041d78b92004c3ce83a315e2021c43f8e2f111233aa02ccbe30746021c02c902f0b921e245568d391ebe309202cc5c90f3a01642e48aad074634e46128aef00a23d7c39683a90756382c71b8c588363075c56d418d804e3aa20c1c1830d96042c373818d03621aac25b8a130b822eea0d8c10b03062f9a0c6c4b704a6060c12b86951c9a2f24698810b0d961b9c28e8569031a07dc1428be70d56284c50689df04fe285c36b824d047e262c4ed81b103b61d64286427f8dfa36344fa828d05d61e3c4f1418d84a6060c12b86951c9a34c4117823d02161b2c1af8bc902162c2c635818d13860b8c3f34257845e08f428e8dff0b223eb4691863d0a8e12dc12686e284a71b2c709818304a61aac08586cb0dce147412b8a0d091e07ec0fb8bc90976093413f898b13be06c45cc44bb8d961b5c4fa862305821a844ef865f05d6278a247c18302161b2c129835f8d56214a1abc6410c7a1512129c10b1aa2094c287810b186633ec53c8c6a84af28142c881fb1792094c3558a13141a28641ab86e10cee093450b8ced13160b040d889de84a707f40858d511866042c0fd81f717921ba4679418d8a4e300461d41838306063436786cb09d2063625d825302161b2c0c18dd314261aac0c68257074615a40e0810b0d8230845ee4257821612ec50986ab17861b2c12b8dd904fb33ec75d8ec084af1b2c12b86fd1b1a27bc147828d05962624118822d13b1095e36b830d12dd060e6ff810b0d961b9c28e8253031a15a40e0825709e2060c274863d1a462c1c7529061024e14c212bc4bb0d961b4c49282c703271ad476041838306064c45f4253831a042c2e585bf1785063625d86cb0216095c0c6851d0dce13c413e8a130d5622d41af82531a621a544e181f715120a14342886486bf1b742c8427d8d960634278810b0dce095c25d835f0b7e12ec129827d0e6a1b2c603868484a7123c36b86d504a61cd2247c6cb1bb219ac28e84bb0ad2070431e8c070c4630ec24781fd0a250d7e08586cb0dce14742c884f106bd0aee01487ce84ab14942c4418d897615a40e086cb0216095435585bf0a3a1b9c509818d05761c420c6c10b0d961b9c28e8dff0b220edc0c684e884ab1b6c12b86cb02161b9c12a850b0ac21b3c388456183ee12ec45a825310ca0b0434285608a17095408586cb0dce1b6c25d856903821b7428587108dbb22d412986d28db7095c25d856903821b2c08582550dba1b9c13e850b0d9f11c4760450b8a3a37fc1db818d8a16060c12686db031909f669881f706be09f436786858d0a1bf4623828d1d362f44760847712ad1b7612a86cb02161b9c27486dc8dcf33646e98dfe8dbb07dc25d856106bd1b3e36b82530da915863358b170976144e5a28bef174210ec460435f86ae094c45d86cf11710d5e2898dbb13e5095612a87110a3a164415dc471070d0956365810b06ae095c2b481c1057626a428e85610dae1b541af818904aa351c36dc5471a4515862b481c10a1718f4277cd231d810aee36589a90a3a15842c889f71d81095e25d86cb021607ec12b86db09de1aac27882ba89df1b6c12b86cb021607ec1ab84bb09de13c441a44ef8db6095c365810b03f612ec277883f1082) (q (ReplayFast.packedGroup 6 0x3a046c9424f817a0f1c12782778b76023c5c08b311712011476c80091d9d093e05e81c7007e28dc67d8b4317e610ec62c83eb191a1a5a0efcfbd075e1eb411182410cd2093c6548fc4817b01ec79f8d9b0d6204f40ab8e95080a02f45af8bf50efe2dda0d6c3c90f4a3b5a05ecf3f1b3601ec358813d183a02f40ab8d6f1d2a10141df8535035a16ec1098f890a56358432287df0de2077c5d78eed173906b65f98b750ece2d720abc03f02ae307479f8276817b01ec358813d1b363cfc05e8b4517ea2ecc5bb8bd1077a0ed43e0838517f102f601f81571b360b7c03d86b1027a0db479f8fb908b60efc05e8139035a0ec42a885bb098219c459c8b6b0c762d4a338c67b08c21ee43d88e0b0fc219c45b341ad85223a5420286b1027a13040d68b6b16a61f145e641ad881e0f940d640bd851e0a4479f803f01c602f474a43b196862ec45e78b75008a156416883b112fd1bbe5c08b7d076a2d8a20dcb4517f2106c5fa46ed87d63b021c2ccfb16bd0e0e53c8b5e850f0e141c182868a4b201c5818525187d1ba622d832c8dcf2cbc0de8b348dc7116c09d845b078e071c62146e1895e10ec7cc8ec08dbb130436dc0450b760efc4aa80091f191b5e2608ed71a8a3812360c8050b1e0fe477842f18c8a1a5a16ec03f1f7a0b7434b8a3682bb00fc35887cd022605743604277851e0a4401f8fbd1d2a1ef405e41ad8c060f7c1dc8b07050a336c2bf82f0817b00d4393840f0046183c1fc81ad04ee02f2360cd210d823a5236ac3c91b6d1b4e74a80d51f1214dc7de8ec10bce1b3c1ef81e51932103a367cec10a3a189c2a643339baa147400c83328cd33a6c333866882df20142c7816f1a7d1b0601a8da68d2f07447c443e987f20fa2196c5e71d82375467d851d065a005c54886968adb19cc54f42878e4620f43c582868ad71ef40ce44a982b201b400e816308a60e5483887a90c1612a2286c5591a4e226a126c7250f2a1324022845b078e120c1de843b049a144c29f850d09d615b412088370e35016e7c4803f0062426403b8f7d00b607442b586b08d7f01dc58746b587d62c62289c4af077a1c943ca8512833f038c13a811f033e02ec1f38e948a6b179c377450d877a12bc66e41df877a12bc7b9404383be3ef402141df8bb6226429a8fbd0816102479785af1bae1afc0ef83ad0a91010e2ed80430a191a9e1098ffa8947128c06246a19a761ce462e46598cb241ea343caef15a51a1622085590092420438f83b10e75128e16884a28cef19bc7938385070631ea32fc5510b76389a32bc241105904162dd8ed8804304140f98a050bce147c0f180208c83114c4ee46078d4e1c922feccd1154d172e2948eae8ad7033c01142bf857e1efa234c67b0d0e1e1220fc6ab0b3d0c56234805085d700a46b28e391b5108fe11f841f062908962618a71076638d20edccd10fa2370a055c3f3098202aa0ebc2250f25065e3968df281d304340cd4059811a3c5202ac0551782016401880551776076c363405980aa2cdc0748059032e015404384b50d8e2dfc358813d03ae384417541d783ae16ec2b0c79d17850bae3cb8b50849b0ef47af40e980aa2cdc12680e900aa2f142b084e505d51586126819700b201545de84af0f3a19145e18b931dae37d46b243719c6a2d42126c19700aa1b1a0cbc055177503a602a8bc500b2158407480870c8a384410880e7109e2dfc06e8b5081d315845dd84e50d8e1914108879d049a16ec5e1405389ca014c087814f1bb6065c0cd837101d1158659b8561176e106c5de4561982e2edc68c843b095a107220dc43b095e1072131c0b5202d09364e184310836108c47989bd1b7e26da02ac263049a015427ac3a317b5098e0608262897b2d7406e8b8a879b00fc6f7901f202a1fda131c24d00aa098c2e1839b17f1098e1268b4304c6015412680591c2219141de84b5135a0f346288e410f45098e2b0824d097a2d0c02a824d04c601645f685c30876298c5fc853504fe3cbc2d7880d0d52148c27a8b9e8ac3015402c824d097a0ef45a189ad0a8f19145cf44bd80aa12d402c432d8bfa181a126c24d00aa01641de8547065a219c55684bd074636b42828fd8865b151c126805500b20e8c5eb85c91efa0fac1964547849a015402c83bd1b5a3df4282827f0a8e12d47654547896a3b245d94543922210d4507424d80aa016412685430a8d156e70880e68a8f12d42e4808703ae0ef42a38eb50a0a3b2c59a45479662039c59680dd10b9150e02a8059077a12d4551424d849a2d1c3228055049a172402c83bd174612d44d6450d9e5e413a126c05500b219142e483a30a1a28945138b3b096a198c3d287a10792150c59f801f0499150e3ca83a316760ef43ce8f890a262d142958eda8a273a5481087ac8a1b0ef428684b509ca17244d689991386009c108855b169914362e483bd096a26b4718899917361e8c004843b19922e42285cca30f55076e6d6851503b5015602a8be489e32b8c013874c883b3b840624315883a245a11bc315124d015611b80c100a9123e237825680ab08dc72a823700b201545ea8b99091e219c5f0448f867a2f24247846f16ad123e01583f304de373c3d887b5091e3a7c00680a880ab08dc02c80551c222e145ea840701ce2d5c06e8a4d14a200c47be83ef1e562f9c2de890c80ab2e1425c8bd5080e) (ReplayFast.packedGroup 6 0x2fbc59f83c702ae2d640478b871e7e01ec6cd8beb0d6209245b84345896a2faa0abcbef078e023c0ab8b8686670a141fd8632865b3df408c8fcf08fa34f41f3801d07390c9e13788e6864b3ecc0cd431b824e0d9c26c876e85e3360c84042df87ea3d7216ec5f109ae0d8421b42bb9f1214cc7de801f07723a5479f8c1d0522224c2b34287807e33ec2f38e950d9e1b4c122424d8daa1cb20fcc39f1c59040657e8f230d220c6a031c33b0cd1005600a80630b260e8c2b08bb880c700540318bc309820af45e085bb1dae1e8c6f88aa91749018e00a8bc3166e018c5e0810116d2110436e4101978616ec59b865f176e04045df8ee301562d42080cbc3166e12bc21d86da80c7005459b845b00c62efc26081f907462ee401f83c706ca0404043406399f62cdc5a886ed00c507e65b4844119f60dc20f1c6451725077e7b284a8839f378473741bd8882128a010c02d1f8e00842c1417f89be0d8c58c8c89086d054601a81058a760e2a080c23d1f7a053c3cc803f180a123c74a8dd51d821474560801901da0f7c313827d020204347b28cb10101040601f8c05029e0f1c29885e3178a3cdc2d481011c92062c19b4101881e13a4148837706890206393840f08aa0402010c1cf1fcd005600a80210746143c0fc8b010d7e2ea45ed86871752143c0fc8b0108de02045aa81bd16d900861d183c7047a2cec010810b044e2f6c2908aad15de04145e3815116da11040bf8c0900a2316439583eb1b2e41fc7018bdf0cd6177c1b486b9151a1c343f48b550a7a3aaa0bfc227020a05445b68441078e042c5ed8ba90aae014462c872507d61f8409e889f00e505465e38151075230247718e3516a905461e3810b17b62f1c5d480510e5a1c7c3928557044e3d7c2e285b717be05445cb81e3153905461e3810b17b6155c0778a47148600a40d1889b18e20b3c1938aff17b210ec29f8cd10cf219da082c3c7021605fc5ed402196760f1c11e8fb717ba00845b68105155a2bbc0478bdb17520db47b78bc70b7e424c5ef410582d20414174836702a22f6c0ef8b97006e07cc2608441049a0024416804f023e1cac13bcf7516a909362a885bb08823fd461b41df8aa216ec5238a430052077c716804f0cf219cc3378725050e3fd20efc0291c5a19cc2f88bde82a304145d48559158201ec5cb8029009e1cb438f889b0426179c30f4105978e0db45d4402197ba2cec1e3810502a22ab40478bdb212600845ef82bb172d0546524807b029e04341b3865501f62f6453c8b55012a05447c1410597ba2cec02283c7178e077c5ed808f020a2ab400480271d9e2d5469a8bd883d335946c1850c83bf2cec5ee845b03be2bbc28e8ba915822e5c028872d0e3e231c1c58387059e006401a83eb0276341c62c41df80f6053c5d480510e5a1c7c28681c683af0ed45d441c795822e5a0bfc0510e56365c33d907b0ed20fac1f985051d562d520b7c3a317b902f61d18b3a802b016c3ce823d017a077c00a84c102de09dc26083c7049e0b7422086db1c6a2d720b7c6e903d1005611e81e9017a3ef401a81c7168a2ddc5c684410992075c1f4801517f22ecc2ab805118b21cb439583eb1c16365c701817f1bee19ac5fe85b706d23e241c683ad0a7a0c9200ac3e902de00540fd84dd1f262e8433588c083af2e3422d823d065a2fd45fc85ab174200a41268d64838f07a405e8fbd078e071c26086c1049e0b7422081d685bb2d8c0478b7483af3ef41df86c107d200d436d8f6f0b6e16fc5fd82f106d23e2474a83750a6e14cc0eb868318b2125c38683eb0a7a0e320e3c1e9017a116c1e3832d049e3ee40e386db17e62dd45c58b0d005216ac5cf424f9686023c59841e9817a13040f4824f04ef2d145bb82dd16bd093e26082df049e09dc5ba82dd16b9093e12784c106660d642208b4916d617545608b6486b30efc1ac8e3516a62d3c1b6c7e310050d6671a8b4886672d8c5a582dd888238d20f4c0bd03d213047de82dd168a2ddc5e88441083a2fe47cc858e85bb3ef41e383bf0d820b7404786ee85bb2dd422083b084ef2cbc59c86d7168507a605e81e904ee2d145bb8b8d17ea2ca45af42779f720b7c1df83b1049e2b043708b9d179a2ebc3428b72849f2ce43738b2c83d3093c1e38cfb04ee0efc7dc83b083bf08f405e803f08b6077c17482dd06663e6c1b2816108a6130407387ad048a091c19681e9168a2e345af80ab01ba0fcc558865311d6238c4768e9506460d6431388f483d31eb410984c1078e07a40478949166239045a541e996ba2d0c5308a5d17162ec40138df30f9e1cb439586450eaa1c7c6cb81e9173d0cce11e82dd06662d141c18bf4866702f416e86e9038e0f1c1998bf316ba2aec5a14333811e2cc45c4832f94f22d2a120cb5d16862e2c25e8ab083bf02f422d8241168a2e340ef813b16be009c6f987291d3e0cbc0b08c6f1c910cbe5a28a7917e9077e05e845b168a00fc04a8a370342093c1b28161210e348416781df176631c45fc424f97a233ec20d4241817a116c12782df048205843d68641044619a216fc3c70b76023c5c08b31065e2d2a120c0bd08b6093c09d824117e62d745a18bb1004e013c82a85130cae205a120c0bd08b6093c09d82df08b61b4c1d787ad04820cca16fc0bd0dc6093e05e803f08b6025451b824f06ca05848438d2103be))) (q (q (ReplayFast.packedGroup 6 0x133c5c140c18046012c00a822f078e021c6b780b3842605fc12680508157004c00a80230746012c11783c717ba12d42608bf501662fba009c023002602bc1df80ab0163359405840ab8046012c1e38fb7002a08bc1df83bd17ea39a45338a6b075605fc2e4872d1c163a547c4840b03aa14cc0598bef015622445af815117f902be00a80af0045004e00a802302fe004c1d48aa2816319145d04013802a008c025817f0b9208bc2b483c7002602c41df83bd01222f445c68bf51cd20d3410983148027005401183a3009601140bf801309060ef44cc8009004e25545af815d17b9004e011804b002a08bc1e38087002600540bf80c113320efc7db8bf504822dda060c04502fe0024013895516be2fd47718b768027004c011804b002a08bc1e3808701620efc7db8a6b17ea2e343588051027a1cac31d874f16be05d427c842b18b22fba058c015015f2a8c0bf40ad894a129c22781ce8047008c1d18b3b148a292405780ad17ae02c42678aad024a0302058c3a3175205fc00a80b11812222a058c3a3015a2f5c0578a49148a223a056c4c1074605fc00a85c901622f6476e87a3015a2ea2058c3a3175202c41d1817f002a17242b483c7178e024412940b1815e256c05883a907462924522817f002a17246d68f7d0a0a14546c38d3f04ee1f5a058c3a302fe00547188ecb0f461414741875d1d4a0fac69d8b6d0ee60584229877b172d02be1d180b117ae02bc4338aac818312d45ec40af899e02ba058c3a31f6e05fc0578aef067a34945e381d716d902be1d18bdd1f6e00540bf8e310f461e946f8875d07922ea40bf80150b923c2c08e40ad9be205fc00a85c91551008e3ce8f890a5605fc00a85c9004603045a28c3d0c8a1de459940239f1214ac00a822f02fe0f1c0118b451cd202cc1098b3f1ac213040d640239d2a00fc7ea8dad006213dc7be841108a20ee43338661073207042048f8902fe00542e4822f0ad2395404e85370a7614f412b81d1015a008c05880af00c2082418c90130f5a247438582510a85073e22881ce84ff23e415a88f4813b19140188269013909f60768eb3080504766c38dc30c3a2b0c7e581a50239094e0bf80150b9238c43d18e831be215c20e3c5d700a9047608e852e82ff05fc27a83a3057a05fc0e3817f16760f1c0858bdd002a3594396871f1e162ea20e0c0751a5905fe322817f17622e7c0bf80150f3a3e245fc852b077e170c34f417f857a00540e08253007e2d0c5d8817f1b0a2fe2129cac11f7a3084129415d802a08bc1e3815c84a70f1c00a822f021640bc0438f890a6e3a5467d8ec10c4e0f7c01f825304fa100c7348635045a3f9c809827f02ca16dc2f182dd05be0c640c5886e85bf081c419415d810e057216ecb4717e202ac5b0417f8fca05fa15dc13310950ade6588072850f335401142539d823a541ef83c7002a08bc085902f010e3ef4129427f99f63e2474a81d50d9e0a6c116417f877e170c2e8409d813a00c43fc415182a205fa12ecbad1e162e6a128c4c70db2417a120c1610d6104060fd81010d2217ac12e8b0283eb011c0248b6683d313041a241bd80ea407a0c2c12b0ec235020b7c07b1f15055e31f86c482ab179c7a840d38aae06f2017c03f0d621d4c06a85cd01a50056322802f0d8e00bc2b0802f172600545de816f0062055c5e08e11134e0ccc0178015177a05bc4338b7f1c222d4401889a702aa2eda0abc02f002a2ef40b7886702ae2dfa0bec2bd178105be01783a3177205bc2c9856082df191401783a3177228fc00a8bbd047a2e4c0b78c21178105be0178bc307462ee459b8015177a0f1c2dd8d650e0202cc3d18663177d05560738240813b359c018803f1c2236b47be8f891d2a14541fa81d10822102c011865b0cce0cb404e414780623ae41e640bd9ade1eb40438155030a05f416f847a816739a47c4902f0a6e021c11683430d49024e6c28899002e190c1c4888d04fd010e0938f6c805f00540218287012638441d182b701ce2ab45aa84cf01ba02cc0fa8523005e2b9447840b3856e2ab45aa803101662f1c1998241172d024e00a8043050e08f404985170a422ab405e83a3172e089c2ed82fd1aca1cac3a78e1116aa0fbc00b8eb700e5024e00a8043050e051c0b78aad078e1cfc0478b3b17b62b04698851d1c9a2e5c5aa8bc71be603743948e9f01260e1a0a3c04302de00540218147050e0e8c59d8ba917b62b045cb807b1c9a07a45e34147828e05ba0eec3a71be5051e14383a30b762cec5d48e1116aa051c3228b96828f154403d81e9178e0c6c1b3812717b2051c0a7881b00a614341098adf17bd051e5238a430aa22db46f987c114ea1cb40a3882d105e20c438f82511fd6077441541e9849e2db40a781e8850f0e8c5eb424f85e23592021c05b0085090613780dd0621055e2678878808708f4021823d002a055c1208fbd184109061278e1105760a1c5fc8b5d1716133c6f982410e5a191409e871f173e1eb48428bb0850f0aec1278e110c8a0a1c5c68b5f1742359426780dd0e5a2ac438f813d0f5a40ec5d942879f7a007c1dc8f890a6614dc2958e950c8a38441e383bf0b76023c30c8b7b16fa159c776860b0cb6084c3d680d5081e0b744518b8e849f289c1278c211685093e5a283c70ad20aec12742498862108c29641578086055c1438bec82af) (ReplayFast.packedGroup 6 0x546274817f08de13340a884cf07de04044a787d11b3e09420bfc4e9070a093424781ad03ae16f40148ed880b32b0402c415d8e621d7465c80a480b30e1411b824d09d2016425a81d7075634942ed834480b30164237825280b313a4178817f02a20704692846f06ca057402c81bc85e313a417883ef1a4a3ae4237835907d20ec4772831085e313a425a8d251d7211bc1a283cd07563b940dec03f1a4a3ae403a81bd06ee0bc435883a1078e0f14256813d1ae108de18d81ad065a3594396871f1e1608da196c4e9007e15646b2872d049e1c7c785889b065a084c60246e580ee379a05ec0bd037d1b8e2de894f1fa24022370c3f907111b760d18cd10e2e2aac6d246db933e2f4a36cc1e9049a221c12446d7876a129236ad06907691b4e1a2831b0a26155c35687db0aed1b4628283978aae0e5c2bb86e516351b3e1bd85ff12d10bd61a6867b05e915c657485370ae2175a363c6730d3d1b1634d846b160e081a0dac28103691b06140855d0b5e375c7c240558b6e171c02a41c78d96071a183c0351bbe361a112c307044a171c124469f87e6314a112cd35060e0eac112824884a731f412946999c220eaa34bc98107c10ffe6c5854487c311341dc42678502157456b83130b1105c61f0825482db05b44648171123d0996132826705160a5451a8318822b11341dc83ff0229095675d8255080508ce2828e08846308cc1e7895f128a08c4495417182e224821dfc4c501ba0fcc1df4687845e3a4a342c22f069a19ec499893f1e0e24e2337c66f07a50c5e741867b062e1d8a341c87710fa3c1c44146779be619c66e48e988cdf318c276466789d6216c25c84c507d10efe1a687ea84ef037459641cf8aae0c6a0d5c7d71b2e41fa048c4c5035609dc2ab8fdf039e02441df466385d6034c1b44277898a0b7c0488276835713141e38091035515962b285631a7e0e3a32dc0350cb5197e52f8a63006a256c32dc38b1c3a0e2232ccdcb00a1195e06e8b5e8c7f04f48488c708c67116c262813b02ea0bfc7b8461f898a187a317cdc90e31189e7de83871a463ce230fc67b1e62013a30cc4c5159d0cd647888f709e61bfc47940158882005217ec42305fa034c19a460b996e1ee470585b48bb7023478a831a8baf33ec36741df8482077a2eac029163d174e1e08ce08307120c0c145198502146214bc28f052d1746368810a8b9b3cf408545c98f92042a2e2cd8102150a062e9810a83870fec73541bf837e0a040e145c39d620eaa2dfc3ab0b7729e41e645a9895a11a22d1cdcf0f621ed464f8e9f002202922c7c5ef09d9160e01a838b15a20e222b8c29103cd0d6e389835b0e290bde836834482a70fcc2748d6504de1cb43948a790f0e3a7c31480a9068a022424783cd08a619ec0a9909105ed159e58e831a8ac331d417e4119823213a474b82850c5e18d47eb453f81ba0eaa29ac8f711d60bb4474453381ba2d32193c0dd064d14be27086988a5b135423e42519e16129211bc9e904a1004e00982368a47004c656451780263e8a289c0131831143e0098faa8a1b004c52544f98026293227bc0131ab513d60098a5089d3004c5e444dd80262a02267c013186513360098c308993004c66744c780262b52260c013161112d60098b3c895f004c60544a98026300a252c0131829128e0098c34891f004c5f24437802633c2211c0131a6510760098d028837004c6664411802631a2205c0131a350fbe0098c2c87d3004c6a643e7802630ba1e6c01317c50f1e0098c54877f004c63343bd802631aa1d8c01318c90eae0098b56874f004c5ff43a3802631121cfc01318ad0e360098d56870b004c5f34383802632ca1bec01318810dde0098c8086e3004c64a43698026325a1b2c01318fd0d860098c9286b3004c648434580262dba19ac013190d0cb60098c828637004c5d54311802633fa17ec01319ed0bc60098d0085d7004c68242df8026316a16ec01317a909de0098ce884a7004c611425180263452126c01317c109260098be883d3004c5c241d780262eea0eac013149d073e0098cee8383004c67341ad80262e620d5c01319c905fe0098cec82bb004c627415180263042092c01319e504760098ac68203004c60b40e580262a12060c71f2055020e2fa8082817b06ac60f40b3804e411a057c3f320f502ae072880e81230fcc13780dd0cb1008e08084e8802b367c61b401382fe00542e48569078e0e8c00980af015629145248091181202cc5eb888d017a010c5c184cf004502f65248a451111008e055801500460e8c52280af18120f1c0bf85c90ad2024400980b317ae24f45ef8b8306aa012c1178087088e2e5c10582eb10fe21dc33585a3066a0df416388808167130401183a3015e02ac60483ab017a0144059872d002e00dc38f9027172e084c44d8ba8817b005401183a3015e02ac60483a9009608bc1e3808700a21c940598d7f002e00d41b2806d16aa24ec5b640b3815e0eac1d48015004605fc2e48e3c815f004c1d180ab015e12d426084cf099a2f645eb8aad1cb22f7a055c79d002702ac00980230746012c06080b3096a13045ec8bd705c2395c0688b551bb63a846f98b6d0e52023412440b3802602ac011804b002a08bc0bf8569078e3ef408e81e9099a015402b801f016602f208ec0150046012c11783c7016639a2060c3a30182)) (q (ReplayFast.packedGroup 6 0xf641ed80a4812316e41bf408f8ca2111433f406589861a7a010c94f1c42031200ad07b1c42253a000c24d002a000435f805b00ca023c692802101ce131429f9099103a1be427484eb104a024427b873f0845023e00a800100ca023c0b48b12811f0054000806500b61afc010833d09d2123c33d83450882023c1f9808d08c61ec46bf814d0635023e1de82df15260f1a032c05b0d7e01dc7818077035213a42378021098a0bf439f815080030054000806500bf123c047838480030004019805f000208bc11e803f19f603cc25783a704ee13141f980b30202425c11180ae8203133c07384eb07ce241c07681011abe245435584a30bd61a44491410187ce1ac41d787ad0306088c12384a30d92173a079ccfb007e017c032853f07560e141f98027063615642d183cd02c2425c12282131be6194c396826d0e3e1ddc44d81ac8167039c01f813b11aa234427580ed02c2425c4008640815f02bc84984f2815f20147de9095066e102429286c280cb00040f4405f800233ec25a83ab03d20d1402cc3f301ba009c26286a080670e1439f82dc8043132439f8884800301ec00080210066017c6cd810d01f6016202fc0231e7e12d402283ab091e0e141a282dd004e181c02740238b7e12d2010c07b00660d9c010814f021a012c01140218066000425a81fb06ce01ec117823d004205bc0b1822309ea0552010c07b008a017c09e86b1031e15841d58385079a0b741f985590041017e1d58385068a0c6c1e68dcf0ab20f144bb4033800200cc6cd804b00b316fc129404b80f605bc6968223003a077a019c00109d212d4025803302dd012e025818f0ac201641de8a79071901661b6837d14f20d82025c07b1ade00ce10983ab068a02cc18d400180f608bc11e8cfb00660d9c000814f02120b6c32a84f51f05000667d8033006a08bc11e804b096a047c03d822f047a00040b7815902c60a5c0ca822309ea0a9a000c18f070a145c247831b079a0b742a884ad080e0e042ca825f0bfa1e443df8765000e000413881eb0915012e03d8c1d033e1ac2019c78d00663cfc2748385068a0c6c54982dc806713a401984cd099e12a41f383c50dad00ce2748385068a0c6c1e683c506d9008e011819a802b093400a81d680430e04652401580660084025805f01ce07a4262853f091e016400a8117070a14fc07385bd11aa235c27984eb0e121bfc37d87050906233c46d88dd056a236200ac38500be012c01081e9091e16f4073853f00b200c4262806503fe0052032c8f111e60cd427984eb0e121bec382848304fe23aa02cc0870222040407d80f3109d0086025805f03d2131402c81291b663bec0578f4909d6123c1c2831b035a0f342a8821903460f1421d88151076019401040af806a0e1400ac4c5091e0c6c0d683450aa216f400a8f0a80b3017c0f484c5010e0164771811318850166025803500be07a40578279096a0e14247831b00a2016439640af870a12d4043804b098a0114057848f035a0d146b284410cb21c9409e8cf90d620b72057c4c5035a0d14014842b05a9012e0eb8cfb0096039c0f4853f024a0af42678087094a044410c8161072a02bc428412599f607a429f80e7057a0402088c08705750406043866681e70bfc1ca8132809707a40258cfb01ce14fc043804d0cce258409940af8efa3f9a02fc05f015e0404079838308162f042a8861909d102be079805f09d204440f484c5015e13a429f848f069a131418b898c815f133426783a7129e3884057411189d2017c07981e9098a049472a84c509d208240308111028e054633184f6828f123c371831a824b1334267894f0aa216f43eb8e231d12365c1f382f51c0a0b3c84384a881e7017c15e84b48043019c010405f89d2017c079812507062f041cf84c50cf61a7a092c4e9024a13141a680510e5a1cac705874f1bf60ef44a78410824b13241d18153083503ce27480f307062f0401a84c500a237b439585051b2e1daa079c4e900a21cb4705848f129e0e1202fc04b19f604ec026c08701ce212c29f81e8806709340268033067a12d202cc2190b7a382c70b871f194208e4323850513a900ce02c804d02d200cc24781d7070a0eac6f98a790e5a0f3438f815900be0d144e28aa10635017e6f987291d3e1c946bf872d1c2e29e42a885bd0d02009c71683f3008a110404689a11ba233e405280a906520b7406d87ad0292084c3a2823904761dd41dd4033806a017c01984f509f203cc0eb8385023e017c18d848f04f20d142de8219116e01441a4872d0e4a382c0f69029164503ce0a78e3f012a042416d80e303a5017e0d681d70ace0e1202cc04d00b2017c25a4059870a2b040eb8cfb035a0eac6f9872d0e3e3c2c18d404d80b20494026824c81cb03dc07982ed027a1ffc18a404d89d20544072840b099e13dc692807506d2051c02683b505d503960a880e503ae13a40bf867b129e1f5c6cb84b5075634941f982f682ff10442668d2506e2023478a841c81cb13a423784cd09ba039408085510b7a05fc2548b271a6a10e463983e707d616a20bfc46f020213a44a787d10f4e12920a8c1510709054e2a8867b0b7a3d820a8c1d709d2123c2a885bd1c4d04960a8812515da12d2092c523049a05fc0928153077905fe29184e9009e1cb4705817f129e07040a9839e82ff148c2088153086d) (ReplayFast.packedGroup 6 0x4f466887d1194e075c02a8306809b011402783c1080e12b421d87250e561e547a38d970ba6122c2a98555112e31842308331015635b200dc001049a042c247801b07560fcc026806503ae018412486730986171c085848f063611947108dc280cb343403b86f90c25018600d804d049a018435c801b009a042c27a84f91b66058c03780710d6208ac052806509be02b45764065849a0eac1f981e9098a14fc03240a5822e19a41ca4065875609341a28065026901be12683ab07e605640b081e9026a0d14262853f00cb3bf4350802b035901861d5807503d2039c262853f00c204f40b081751cfa0d12030c1d70216123c35c86cb0b260c6c1df84e9098a0fcc24180650d4201841a28089119901960ea850d000e00ac0d681ff0ee6237c47c8345028204fc3598d3b101e1ee43dd871f0ea2330c0bd821506a60a22030c4c507e61a8463683450e6e1dcc229871f0ef606b2026c24d07560fcc085848f0906075428684b5004e0184124804d1be61cb4394872b1c2e3a7c6cb806503ae021c0b4822518be0d1421c808d134218ec23180a501520ca433586790cf6037c06d84e902920c6c1b587450fda1dd414485b704c208540ec823880cb0eac6f987291d3e0184124802707e6042c2478d0d044e07a4712831b098a14fc63683b705aa1964044800f0c7e0d12030c10b091e19cc032404d875612d4013824d07e6042c24784f509f201846f9872d0e4a1ca438f8d7f1d3e0134109831b1986003c63680a503d2163406c867c809b01c47c581610099018615682270bbe32ac038825b03ca326200dc4f509f2093401a8147003602ec05f806103d2131415681631dc60d1422084b50216123c27a81d509f2014471d872d0e4a0fac1f683f10e3e01bc109822906360aa40f68cc3001e06940d38de3027e0712037c07100de04f464c801d0cb209d467140bf81761ae427a84f9017e021c0ac84df18be3864253844f01c6038474882291cd102fe01a84f509f2089c2ef8a8d1c8a13f41af40bb896a1ae401a810b091e13d427c84e90cf60c6c2ab80bb1c4e01442db872d0e4a382c38f8d7f0aee1b5428283450aca34d42d98227010d02ee18d810b091e13a433d84f509f201840f484c501a602ec1a281d702c21eba05dc4e9045e08341a6868280c30ab40ac84df1aee15aa00dc24d1e920d14220846f03d213140a386b9006a042c24784f509f20c6c06984e903c204a41b7882103ae01840d68151017e1c24182801b07d610041fc845f1ca21ee435385b2803702ec00d80c71ae902fe12684f909ea042c247814708de07a47a48345098a0c6c06984e903c2075c41081ad02a204a403084410d7202fc13d82fb04ea3df41f583f908be39443dc83b90e3e12547f58213068e0aba05fc4f909ea042c247895b08de07a47a48345098a0c6c06984e903c2075c41081ad02a204a42ab8441017e0fac20083f908be39443dc87bb0e3e1ab47f582cf04260c6437f8e44817f04a401a84f509f23a9405f809707590546094806101a6110435c8ac912ea155c365809f0f721eec705871f0ea21ab47f582d70ee205443358ccb06920c140bd8273129905464b98575061608d44af41478216123c12682490986051c25a846f1e9207a41a2907f0f72382c18d855701a613a40f0889103ad051e12682490986042c247831b028e075c68684f302a20d140b083d682a319cc70180d30f7613a473c804f005216ac0d641478216123c2ab824d0492130c33986d9112208943eb8faf0689035e0858000809b04cc02640c3829a08fc1ef86431bc23cac14c82a101aa054c0b585430926125c061814701ae10d40a8817f07723944520415182a211cc4bc40d7847e05346f080d502a63cac0b58543092e051c19880c30906035c14e82990c86245c0b7891902aa18e440787fd057223940bf815100e6091444681ca82ff0a841ef8f35080600d41ba838b036e13ea0b7cf2b0926378414c83df0c8611c41dc8c3f13ad05ae2178431122d054e4c2843511c1030e0a6823f1e56125c0a386350c5a18c4300861709063784150829d0522030c198815313fe055421a8a1b0c9e05ac35785930a7215120b5c8110d1a05244e5816906f225e20aac9190d9a245a0a9c33102a623f448c89170c720ac45434153866210d450d863910221a340a489cb02d205ac4bc837913f105461988f2b092e120c6f0829901860f7c321840309e6000401a81690b2639441ba81490b5e13fc3a486151026193435740cd882603342068f2b0522180c325814d921210a42158916828f287421a891a824b0acc50540a7814e2ef4306824c819f1efc3ee84911d9a0242053c0a70b7a2fb415e8645024a2cfa053c24d028e2cfc03c822f0b2600c46d98dab029a0e2c3b683d307aa1504067849d0bde029c5f8821300e2060424d8f1307c505363ae864504b9029e11d803f17ae0f0c0a38b3f049a005c6f4807900ba029c3228b9b0b3e2eb2053c24d07160f542a085ef0b0a029c5f840cf849a051c59f807900da01bc01886451b660e241c580cf050d051e322812597363594396871f1565047e06e8e9882230ee453f81110941044e2b4822f02d2116c2ff837b06a21f6436d411188a2391a084cf4b176d04064228dd3108502462a8809081e701446be8b22818b00d43708ef0816733ec12a8ec0815f)))) (q (q (ReplayFast.packedGroup 6 0x16241cc80d91b2a087c76040d98aba359c3c082810165033607081e9146628c40728b8b0aa203645c780df0b7217540b180cd1c4e2dec5bf8b81052e17cc0f9825881cb038476a81e881c303945c480d7087603845c58b8f096233ec7608f41169503960f4807f16fe03945c780cd17162b045bd8b1d16f903960f480d91d7a2e2a070c0d9171629e467d8b4a81b3036407040d783d201e459880d701c22e1a06bc1e901ae3e845c740d783d201fc5bf8b89078a1aac2de864501ad033e3ee80cf0122038e7f18b8281c32e2406d8b7f0b7a10ec1e2804501c2404459587250a0a37cc60d8b4a81c32e241978381170600fc1ce8f89006a2c641c58dbf0a7614f417140df9712036c5bf843b078a116c02285930d9619cc35584b11ab213b408040db8c1a07a206cc9ab03d1033633980f2814f3034245407383d2393c5988b8d014e0f441ea8f3b16fe01cc0668b8880e701cc5c183c31582035e5bd859f16f901ce7c4803f1d2a14ac2498499077201cc2a78b7d0426265c3ee859a819b07a403f8b7f1c9e2cc45c680a70d960f1405e8b831f1214ac54a8b7c817b120c1c88407019a0492053c1e90b8216e45bf8f3d1715028e396872b1c2e1d3c11d8ecd02f1027601389ce810f3ef44cd406f814e2fba008c031071610cc7be85050b6e0fac67a806e801b0044006901080df0f2c22e405f8ce6132c2e38c4912de0c34508402b80363844035806f005613a400d86e500be089c043809d0f5a04f41e684b9096a0eac29f8ab0813b0b7400d816900d600ac27486e5096a38441d5853f01ce37cc3928d7f010e0f34846850e810f00ac274801b00d61b9425a806f091e017c70883ab1be61cac3a7872d1c1614fc27a84f9127a223412483870da20c6a035c1d7014609241aa806f091e027425a8169010e006c01584e909a20144396872b1c2e1d3c7bb8e9902f2084c06c853f027a01ac09683fd006a3d62051c1690036156c0518e110a7d028e01584e900361a4c04e84b502d2021c4258051025a046c392872907560d146bf8e9f004e143c62e844709ae202a04ec01b005613a405182490d260272051c169003601bc7be83fd01ce14fc1d583fb07ea00ac274812f03ae123c27a84f90d96171c1aa88d70bee394478083e1079a39fc1a2409d803600ac274812f02d2092468483cd1efa0ff4073853f013a0b74795840711a501be00d802b09d21a6c0518f6700de3c340978757040a15ec23f831d063e112c173406f814601bc0eb84b50636042c1c28b1d160e06b2051c169005613a4037851d003613d427c80a310120f32051c01b02160e1434d8483014606b478682010f36021c12482b31efd028e00d831b03ae042c1c284f509f2029412485e31a462c8203bc5e301ad01be01584e91c9a006a015c06f005606b400d84f509f22222037c02b035a00dc00d85ad09ea13e4174806f2132017c5838c0105a6149c0fb80bc80df006c01581ad09ea13e40eb806f160e080c69182d3096a359c1d580a9079901be01581ad191a075c1c2848f069a006c1f583fd0a7e0eac18d806f0eda3ffa037c2190aa21d7454b815c806708340df402b803600cc247802b0636068c03784b518e20b3c2898c8b01bd01be019802b05d206bc10481691a82039c1d58333064d00ae019848f0636068c2ab802b068a144c0f7875f0e3e3a7c3968d65096a01dc6d7853f20fa0eaa015ce11089a0c6c019848f035e0ba40b4853f01ce0eac08c826f005612d4107804f11ce1cb4160828514461c7c03784270c0624743bd403389ea13e40d782e902d2042c06d844d01c200cc01f811507c214fc07383ab06362abc13784b501460f347cd8241212e239c12382230b2e19a429a40a38a9e068c01582e902d2013c39687290e561c7c74f874f03de028c55e82cf011204f4707810281c3036c70880df835e0ba40b4853f01ce0eac08c826f010e081c43940db82160e1427a84f9068a036c0eb834d06361cbc78582f3079a1c7c13784470e5a0eac1dc81851aca12d206dc34505d20c6c28982e501b612d40fe807710e9036e085824f0709035e12480a50635031e3328143097e05da02ac56900a902fe6bf8443205a004407240bb89320e72056c0510e5a1c7c66181a11c16361c6d18505036102ae26885c7150502a625c84f0814b0f142e0841e80df01bc47789bf085a26ca037c06f11da10844dc406f8832105c47a40658e961992030c4c501ba00ac1f986a080b70bd43c38e890f721f5c3f940238d560f1425f90728037006c06b848e80370c6c011824d00c20eac00d83cd00b6019403a8a79096901961e683ab068a02344ce81e880b7155c011824d0ad2006c1e6843b00b612d403a807703d2075c02a8e2309d21dcc0d6806505ba0e041e08a7303b60e1433981c70491019602d84b500c2095a02dc24d00c20eac00d85ba80470184126801b00460f3421d80311b5636cc02d84e9024607fc08b81e9063607d4017850f0aae0b743a1838107821e7a02dc3cd087619ec02d8ed108c607a41f58d251d4a1414369405b879a1ee43d88e0b0e3e35fc18d80490aae1b547a3834505ba36cc2b486b100b603f40eb805515f60ee2030c24d003600043ce810b091e0f3421d82dd07020f0418d8cd10e4a018402884b480c30b741e684ad0782042c247838108760c6c66487bf0ba6) (q (ReplayFast.packedGroup 6 0x185404385290a0200ca01dc3df01a2378414c803b08b103d6021800081e3056426f8043006e2c1c00084471cc20e3c1dc86b713d903b6021815909be353c07980f101da34b2079c4df02b2353c0218ab9000103c626f8159094e1af46a780431df23e2c076c07d0001010e0768043003503b6244835c80870b8426c871d088e03b401d803f02b239c46f086030086373423c40ed82b2409c0dd8d2d00fa006a071c6230d390386737820a814700d47c4810507a900b601585b70c8a17942f78b9f17822fec1e983550956028c5a18f7d1b5a304c28a86310bb21794322802d04f9028e01480a3009d02de4c98bb080ff00fc3588e950e4203540b3402f805600bc03c8b2f00fe2da40708b7902d202dc0548e1116e213b444383d10bca2dd205bc02b005e03845bc807f16d20d540b480b716e213542be8b4901ce134406e88f112023c4c46a40b7805600bc03c8b2f00fe2da40708b79110e2dd45608cfb16ca2d246b280dd0ce100be0158169005e00fc35887210fe21f1a017c0e316ea03845bc816901ca2da41aa85c709a200bc5b888870ce62cbc6d58db31e2602dc1b78b6b159e0ecc21940b782d22d24073813501ba0c4c482402f805e0d2c015402f81ca2da45b68b730a16101c0768b71005e2cbc70880b6805f2dcc6d7802e81db03845bc8b6909a20d540718b7502d2116c44384ed165e27ac6d58f131b650396306802a81c73b5401540e18056037c5b88dfd135617bc72784ab1f720f5459780a90d6a316206fcfa1005502a6015807f16d22d24597802716e605a4027872b0e9e039c25c80dd14f202a455e8e9902f62dc45b5813d028a2de41a4869309c205b448988f1061e0bfc47d88ff0c420b6205bcb4914f22dc406e84b902d2039c015885b09c219dc5bc402f805e0af45ba402f969200bc015807902d236cc5828134805f00ac03c8169016e36cc018812f005e07d45b38b7116da155c06dc3f301b30e041e08ca481af072403482bd0c8a035c0328a7d165a0afc5a640d7965e2ddc5b28b1d16cd031e42580c710d1033e15e8b41158203365ce8b1d175d01960a18064818f101c06e8b54812b07240348e95012a031c02b85ed0bd21474313838707ea021c6df840f07ca11b4344816c818f3a541e88abf0a3a189a04ace9515823e242f28f3b0ae23b02033c0671b2a15742e68281057a147456b86c50b11019e0338d951d8233ec076821e80cf30a42e2851d043a0a042ae8e4b1b2a031c1c78171018e0e3c70f82810aba162456b815f1b2a115c2e682bd1a7e025481a8066818f0a042ae858915ae057c2e682bd003200dc033c20715ae099c1808f8501fe019c2e840c198b22faa056c07d1b21027606e8355018d02160b4809f159901ce2ab81ab112101c603483d1005501b63c087d480d307a402e8ed500d207a46b4805c80d307a403483cf00d901a60f4805d00d22e342f48e4f07aa0f4459884e101c22e1a036c069171a2e3c01c8b890d5601cc02ecb8b00ba01a45c6803901ae07a41e9858f07a901760348b8d00722e2c06b805d03d200e45c48069171a0f4c2708b8f05661aac4568429085610544628861059a22c202ec1e900d22e3401c8b8b01ae01745828b3080bb07a40348b8d0072035c1e983fd1696009c0348b8d0072035c5c481e909c22e3c16280ce807307a40348b8d007201e459880cd170e135402e8d69171501760f48069171a00e403c8b31019a2e1c03f8b7f0b7a2df402e87d30a5a0ff4335809d169501760f4807f16fe01a45c685bd00f22cc445b821901e62c740288b7b0e5a00dc056871f17020bb46b9403983d201a45c68039166203341a58b86807336cc0f4806316c601a45c68b7d007204f402e8b8105a201b40958b4b011a03c43a0871f1ae642045bf8ed316f501b65b18b8105a201a45c681e9170e1fd4042874101822dfa02ec1e900d22e3405b836f025e2dec5a58b871ba211043a087430e3e097c0718c7680732df40f4806316c601a45c6807100da1ac43be801700722e0c02e83810786021411683431e0a2e1c06c80b7040a0dbc5bd8b8b1a3e2d2a06cc069171a2a4c5c0406382c20e544c3806300e101a60f4889501b22e1c598806917162df406d8b7f0aae01240f486450f3a2dec5c18d650e5a1c947058f4711222e244d58b8e81b32cc406d8b7f0c8a2dec014861b00d22e2c06c8b3116fa19145bd802903d228cc51881b30a0a3a8c308838681b322540f4402d86de00b4042862a816f01e477e406996fa0a042ae8d9501b204f403480b701be14645c040df96c610e416880f51afe1ec4583852707d61624335846b08c62e1a05bc28103d2393c034855d050203641a081b507320b9c5be85cd16f62d8c6ca8b3101be2e0410382d1016e24c206fc06916c6157414080d90682365433586910d36127c5c38cfd1aca019c39585c91b2e12ac701406983d2157414080d90682365421c8c4d043a037c5c48b870b12162c33580fd01ca081436086911f0a2cc40e88b8f19fa12c40348add146e2d2a07ec0fd1b2903962e687c3040d036606c8d9501ca03f622a8457146628c42e540e58502157406c80df0b161624335821d170e31345c48d950872173415e8b31040e0c0413386911e662e3c17c8b4a81bf365422a8457146628c428d40d981b206d42c38d2e81b328c428882810aba) (ReplayFast.packedGroup 6 0x418a008c60d0021004e08585cd002300443ce8011012a00446b4803f1f1202ec29b87ad045a004474a85e51ad21354560829b0bad004600780071daa35a40e480690022135426d801305320a2c14a860504d629b456c80eb0c9628d41aa88a719f604ca009c51d158235a400884db0bca008414d801700260a841478d8d0399004e6b4801109aa17940f382cb0a8a00c400940179582008414d85e51ad2005c00884db100a01b4016803107fd00b62f282a1051e064c0e640218bca35a400884db0a9a008414781928043001c2f28ed51ad2004440284d509b62b042a680210a92005c255800f006201b42c58313005900c62ae86de805b188c6c686fd051a08c40168ad7045900b62bf878103a208b407c8614804341ac2984017854a0a4c14f82a30c1218f42a581cd0a3e079a008c0071daa35a42f2801109c21914760851d08ce11c423983b90a6209941ab8d22802300440e48069001e37547608067004a0fac037804f0e56365c55b80cf17e900466b480071676005c5a084070782003c76a8011167e01f403484ed19f63b0403380e704ee3cac4698a77027a22946ea80190a3a33ec32285e5001e001c6ff85310b220edc4e880d6802f003c76a80071676004403e8069144a289c2f288051ad2136c5a38355002e2d142e0802d06f61a246ba80211536030c03682c30c4a0b1c2af854920a228d2016c5e519f6039c13b890280431a246ba86fd0185005e2f2855d00271e040594011800e01f42f28011168213540384011800e2894288807d0bca01c40038b4509c22d1c2e086ab0179003e0eb8a3b147e004c00b8d9302c2003c5de88091e0a344c642833f0d2a026a007c007166e075c008807d00d228fc51d8013002e364c2a78c4d17860584229880509062e9451c8a3d158203145c98b511be600a439687290e561c7c74f874f01de03741f984c518da00140ba817b0112003c04582ab0646041c0a582cf0e8a07c410d8288802f2da40eb8013100a004403e8a3b147e005c5de8021018a2d42010c007166e075c008807d00b201a200bc1d7147628fc0038d6709aa20247088d471d8e3212009c1d7002201f40348bbf00262ef400b8b691c2201945a8401780262ef451d8a3f09de0f82009c1d7012a2ee41c0806717862efc5d28007166e327c40140119daa075a003c0070022004c306817c8027004415e848e8023005c00d860d002e0084037801b00f215a40038bc30aa200b45df843b00260174084867b0021004e003802d177e00845e18551002e01bc00d80311bd212cc0198b69022e2b3c0094033802e00840378007005a2efc5e183c50aa200c40a187e10f62169455b402d8042001c5e1801700de006c03c80010072018c0178047088200b43d88cf91772028c12b402d800200e400b802100de001c00d8079098a018c0178e051a76004c1f9836f16a1008600b801b00f2001c01085b70bc217742d38bb9177a2e945e280490aae19cc2ba87d10fae3d1c6cb8bbf000200e4031907f005d008600b8e4f0035005e4338069162a00aa009cb01176d001e003822f00f201d400b4007857a1914003822f15d9001e0348013000e0dbc0198f03006e13140178441005a19145cf8b9500422e82016c069005600cc003836f1e0600dc117802d00d200bc262802b045e00ec552837b0bfe15b402180d3176a171c1c94043974e01cc5e9403b80d2318c015403780d200bc015822f00de2f2c1a682e5175a0b4472d8bcb17da0dec2ff8bf10cea2782003c6450066001c01b80690056004c5cf8b9b169a2e5426283f3002a2e842c0866e800f00dc01980690056004c77e8b9b169a14cc26283f3172236cc08b802f0d42023469d800710c61ee45ce871f0b02191c5d04037806601a400980371dfa2e7c5cd8b4d17460fcc2e38673196e1ee47058dc3172100de0198f5500d200ac03184ed07a5004e00988670067304c03483d30055005e03580688027004c0378d910035004e00b801300d2006c117802d805a393a00bc01300d2005c1b78db3022e00bc01b803300e601845b04037964a006a019c061169d005e15e81af045e3d4a009c2bd035e08bc57540018f060004009804301ea111c17083b90cc21b0c14e8165002e00fc6f083888003010c35280008027004c11e822f052a00cc021803700fa01d4260811d098e2c7426e40138076012c0218001088e056c26f81591cc200dc0098189067237e2009c04300760004223815b009600dc0ac8e6d010613a426f8e610f5200cc1038013010e02d451181210331021e025808300660b04021803b00020564736820709be109c72b8ef48027004c14181870c6e11dc213404b89be0564021803b0002398435b84470096406c03d8f3f02c606747388f7b0c1e344c82c408382b2010c01d80011cda00cc093869306d61fbc7c082631e3d012e021803b02b2137c6a780008077056426f881900fa058c7c5803b131e0d0c73a403b80fa137c0ac901b0efa06747c58043007603cc116403b80fa34b400b88191ef60e22019c15909be406c0768033103201f437b8d2d0efa058c7c5801d002e2b640ce8363033639cc685815b02ae1ef401d82c9010617d435d804b027100ee03e80379f1605643be8043045900ce07680f107be056426f901b006e03d42238e6d065639842d68e5707721adc01d8f3f04d2))) (q (q (ReplayFast.packedGroup 6 0x411437a401387d600040088013003e01a400b8bbf147e28ec25c802107fa19b430880e716a2037446a4021805a01a200bc01f00d200ac0008011002e0ff42ec8ea30c8a119c1dc85630042070c5158a59091a0194517402185260a8c0f3854a802f004c1f5801f00d2008401580011d461914255803114ae296c5f580c1173a0144220843f087a00a400b872d0e56187c0d981a30e3e365c28385091986369423285fb042e16c2018c001003e01a40158ea309da0e6c79586450bb2004c1f580210022003c00384bb17ae2e6c20380291aca005c105872d0366068c4de871f198615bc11a89c10e06268a00fc013001e02b400083cd09f213d400d8011000e222434b861107fa0fec1fa866d068a0eac72887c1077204f400f8f2b04161212016c00100222efc25d8bbc804300040078bf309762fb200bc001175e12ec5d640138002001c5a08013167e003c5a183eb07362cec59a80490aae0362009c007096a289451386111d45002e0038ead0969000632280070022002c00080390056004c59f84d5001e005c5a38e11165a039c06e84d1041623c200bc0070016004c59f800101be00e2009c001007200ac4d5800100721314005845b000e004459b8013001e2d1c1aa85c70ce60084367813b002e04da010c013000e002c5a3867300222cdc000803906aa0084262845b0056003c0168031079e00cc184830d138d00ce4f9839913ae038c31689e4806300b4009800700162d1c3398011166e171c000803906aa008422d800f00be00c44fd83991d1a038c4f3842913f100c63448d75061a246421a842b14360c84503402d8026001c0058b470ce6004459b85c7000200e41aa8021098a00ac007802d00be25ec4b283990d1235d437e8e8d029900b61e7895f12e61a246ba86fd128d00860008039098a002c0038011166e004c015802d168e044c1aa85c70ce600c401980fb10da00842ec8b448067001c008800b166e004c2e3800100720d54015803311421f642ec8303168a0e540104033802619cc184830d110500c6435889d061a22e2016c00100723a2c0154021800e002c00080390056136c5a38013165e011c83f84410f6233e403f8b3a802f001c008800b166e004c00080391dc6421c59c82cf00b5002e0008039005626ac00080390056002c2ec85b70026004400b802117861544016806f0ce6182c3db8e2c805b00440168d6503c500b6000803900561354009855100221cb43948e0b1d3e15d4829866b176e321423e812d208a0fac5a8818d005d008600080390056176402b85b70026221c03784d5088e359c08880210a9e0144396872b1c16385c3a785750cd632146f0803f0155005e0058001007200445e2802b0bb22ff43228ba3163a2ed2005c013000200e40158011000e0f4479a84ab001601bc028872d0e56382c3a78017178a2ff42de8ca10a0a0e2c1c38019004a00d41f580e716c238ec16a80dd010a10e4017863311e5005e0098001007200442da88871785002e4ad879d000200e401583d109563cd40058001007200443228017177a294c52a8b9b06aa196c6b28cc716b1005e00980010072004444386c7147e28ec32d8b508017256c0098045000200e40088bc517e229bc5368bdf00a20e0439687250e521c7c74f86450cb6005c5b0802900c238d4636802f0752002c0b086dd1769005e009800100722e8c4438b9a8027000401c802b002616dc00780111782001c5a185ef0bb22fec5fc8355002d0086148829d054217e45624013801e000401c802b000e2d0c0098bf900222f041e884db016e2fea00bc8b71761004e0008039005621c40078001007200ac79a8bed17f6003c0008007168600e40088bc10cbe2d7425e862f1be5004600780110c1a123a008c0110c1a006a008c013004200b400882271e4a090c12580170be60f347bf8248802f004401082270be60e12008c021002201a42f9802a802301ec40d8d6f198a00842db8013000e12d41e6834505ba110c1c083c1002e0e143d98011027a032c31d85c2802f004c1e683c10702110c00384b5008a00b4124807b0aa21aac67c84250fa21efc82984e9024e0d9c248813d033612ac00b402d8be20086009800f1e7600ac27c83cd00ba01ec010805309ca0dcc1a28521070a1544016822104460d6c324800f0056017403d84f909ea2bca016c00f0056017403d8007096a35bc16e838114ea1a62010cf3b001e00ac02e84f90a423cec1248007096a003c015805d00f6011400983cd070a15441e286ab0b72008416e8d6f1b360acc109834510921d1c04840219e7609241c28013079a0f142a8800f0056017403d8007096a011427c84f5070200841d28345088640b439d87d10792414c04884e90426049c1b380c9064a096a010c3811e7609241c285b900260f3435583c50aa2003c015805d000e12d402284ab080e029c21c8443068a043c0a7881b013202047928a0a802f101c05340138002039401c40118c1a0c6a007c00f00d20044015400f8392003c56081ac801f005c0078011005601a400083cd00260e1427c84f5000e006c69883ab00ee14746988001079a008434d81271bfe348c2814021835e13a4298826f0d1e374c2cb824903061aac23a8952802f0044015806900020f3400983850036179c18d8d310a3a39341d584e91dca0d147dd881b0676) (ReplayFast.packedGroup 6 0x20e44ae81da8033006c0038019165e2ce4008800f041a005c5968b3700022d04002800309c22b8477b80690d160d3425c8003002226d44d2875b0ff623c405089948037001c00c8b2f16720044007820d002e2d0c59b800116822cfc21d867b003601a409d84b30d09006e003800f1686004459b8b35009200045a0800500fa053c3588b3b07020f046ac8c8f168900660038b390022003c1068017165a2cdc59a8001168200140778443011a0b4407b87410e3e40ac5a285dd0dd624c409c8c270261005e0018b18802b0f842a78003002a1f6c73c85a1009d00567a18572801b001c5978011166e00045a0800500062d142a885bd078a00343a0873d1c160f243df8015070e3e242828e95198a14ac29e8579080a01a42ce85990cd6410401182130d5212ac5a387ad0e1e03547754015800e00045a08b3b002629f40344013998a0012006c007165e00045a08005001e199400f4009800600040088bbf17ea3d0c6504005800e12d400483ab000a0e1400d800f091e00ac02e8001079a13e4001831b0aae00341c780190126376c16e81dd06890036008800f000e12d424780090756075c00080551e9e0c6a004c01b001e00ac02e8009000a0e1427c84f500063aac01a812113a60eb404b83f7017206446bc4009801e123c0e7800300360044007802b00ba35241a28007096a075c2478045000201541e6800905ba0e041e08e5f1aba1c940908df30755002600d8005070a00040204005803600440078007096a075c247802b00ba000402a83cd000615440028d49068a00241d58a751be60e0439282dd1ec219ac81880bf09d10026002800f003600ac02e84f909ea000c2408eab1b72197422483ac800b00041e683c50b26006c008800f000e12d40eb848f005601740228055000613942fb82490d5600141a2844300120eac755850516560acc4244009800a0d14008800f0b26006c015805d09ca17dc2478551000e12d40eb800100aa0f3453a83811062062c16e400580020f3400d800f0056017427282490d5600442c985f7000e12d40eb848f00aa000c708844d1f76043c1d58afd08fe280c4e6830109d1000e0008011001e004c00b8003001200341c88381000a00ac24783cd070a015402e85511e56101c1fe83ab004e29d41a28fbb15fa07e427285f720ea0922002c013001e001400a901d17f10056002854f07660004006839100063cac1fe800908b6004c1f585510aaa154c5fa8a6914ca2d7c1dc8407004e00541f0846708da11ac39287290e562ddc4b5896d1afe3a7c04686290f9612dc1ee82ee802b37cc004400580060ff40068009008a116c00b801307d60004007801517e62fd45ad8cc50b7a009c03480dd1be638b434087250e521cac30e850519f23a7c3a78eaf015e3aa40028e99173a09bc0474015803a0004006839100063cac1fe8013001e2fe46628407002a01a407384bd004100760018017002600742db85bd0b8e3dac5fe401d800200341c880031e560ff4009801d198a101c03480e70cae008625c8859121a0f3c485401d8006003c00f8009002e000c1fe801d0a0a15cc3e887db1b3e39e46f984d3169d00760048001001a0e4479580450022003c0038eaf07160064012804f0e4a397c67c802f003a084425c8407137a26ec1e7887a803b0004006839100063cac0098011001e001c08d852f0d46082c7438941090e24da006c0090006005c00980010022003c003801d17b62f645ee85bd0aa2003403483fd01ce2d5425c80dd09e21a040328bc70a0a00bc08d8eaf0416232a006c01d001a0b7200ec00307ea004c0008011007e3a5420780d5056d00560018017001e16dc2e083d109c22fea004c007096a000c0078009003d00366628002801300040038b41097205a40098b45078a000c512801107fa0fd4596827701ce002459d8e95080a103c732829105422cbc65881728013000c00384b500262d140008b410722101c795890b09c22d1c15986ab121d000e00b801307d60004007800700de00845a18a27144a2d045a2801d00d212cc00a8b3900062cb400687b11a760022006c021000e000c5968013168a0fac037800f1686005c00e806900022d04259801516722894513800d10c600262c18b2e8007001c0108013168a0fac037800f168600740348001168212cc21d845f0f621ed40068e9f18da000c0049010803b001c0098021168a00045a083c500de10ec00b800f168616f42a8801b07d6004403e84ad08d22ce40168b2f021a0072016c001000e2d04256843b008e117c06c87b11a862cea00ecdb5029e007401e8f088043008400b802d002601bc034800107d612ec32280cc805b004c03783eb0002003c0168bf3112e1eec73c8d650a8d00b600b8021002601bc00d83eb005a013c3958d97112e16f42a88e2d0ce6000457a8bf6805b0084009806f008a00040048029005a00c63228b9c805b15441f583c519490086009806f07d600045fa88970f7639e4058401780260fac0088bc3002e01bc0008011177e0f140078bc10aa2001c0088b37008a00045df8ca500122ad200bc01103ae003c00b801f998a017200bc01107fa2d440eb8013178600045df816901ba039c00b84e108e60acc6578bc4802f0ff40b480e7000e00445a880dd00022efc25c800f1782004c5e1855111aa209c23b8fd3005e)) (q (ReplayFast.packedGroup 5 0x9c0038001001200c40008011177e000e0018f430365002653c800a800f00140058001001e2fcc5f68a7916b900160068007002e0024005801300d200645a4801500222d4400285c71f422d8200cc00116b600445a8800500a21cac3a78fe11ffa2d82006c00f000e38445ae4009800e00247088b5e8013001c0028003000200440048b190c8a2d445ad8b4d1f4202945b04009800e005c5a740078016009c000800f0032013c3968e0b000e00245f940078036002c013800500fa01a4027872b0e9e027c07380030022003c0038023089a12e406e8abd001a05ec09e801d06a1006e002800f0036008400f802380163ec401740218036002c013809f000a00440078ae100d2039c0118bc1009e37240104023801600145708069013e039c00d8019004e000c008800f000e013c3968e0b00462f0c25c80dd001a2f14829900121122eda006c4e10019008e0058027000a2b84034804f0e561d3c04f80e70036008625c80dd10b605ec42584e10049006e0008011177e003c5f9801917ea16f42a8800b175e000c58e868104662e7200cc005001e007c00d80190016009c04f8005000200440b4804f01ce1cac3a780231f62008401785a70a1612e406e80c702f6009608d8aa48047000408f8bf68043006c0058027009e1cac3a7809f02d2039c00c80030002001c7d880a9089a12e406e8abd02f604f4552801d9f9a3d9c08d83011195006e00c800b00060004008800f177e2f045d28bc5002601a46f980dd0e5a1c943958e0b0e3e35fc3a7866516d2113455e8397027a14143bd8e09172500667fe8004801b14bc37a400b800a003c0038b43002e2cb400c801b168e007459f84e10a5e002c006401d800e005c596801d00d200045a0800f16862cd42ab80490006039c1f982771b9e208c06c87b120222cec3ce8b44803b00040038b41001e2d0c00d8b470032005c5968b350aae0124002807d09ce0dac00e8b2f0042374409e86b101b62cea010c007000237045a0401d829e03a200dc007001e2d0c59a855700222cdc0008b4100362cfc33988911f1e1f5a00dc0050032001c007801100022d045128a270006006c271812713a611ec22484b701c224e200dc019000e005c5968011166e00045a0806906aa006c04e8b2e803701a4003800f0022000c7b3811b01ce09dc46586f3119d00660038017001e2d0c0088b37166a00045a08005041a2ce400c8b470cea0d3c00d801d15c201a41bd84bf0d0e26bc23a89a4803b001c59c8b2d00222cdc0008b41001e2d0c5978443011a0b4407b8b110371006e0038b39001e2d0c5a3867500222cdc2e3800116822cfc2ff843b0962) (ReplayFast.packedGroup 2 0x5c002800b00022d640cb800b000a00045ac8027000e2eb400186451735000e0088003177900060058011000200245a88b4f16be191458e8b4c8003164c0058007000200245168b5b145219145a68029073601345aa4009801600040048a79175d00260058df30e5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27383 : (runProg 6 (evenMask 217) (s27383,get4 s27383 0) p27383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h103 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,Z5751,Z1139,Z1139⟩,⟨(R u98 Z2163 98),Z6915,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z2932 121)⟩,⟨⟨Z393,(R (R Z4810 u8 8) u22 22),Z393,Z393⟩,⟨Z1356,Z6070,Z1356,Z1356⟩,⟨(R Z2381 u102 102),(R Z7324 u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3187⟩,⟨⟨(R Z666 u69 69),Z5005,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1535,Z6617,Z1535,Z1535⟩,⟨(R u121 Z2532 121),(R Z7607 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3305⟩,⟨⟨Z807,(R Z5218 u22 22),Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6782 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2790,Z3598⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4047 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1180 71),Z5872,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2233 44),Z6991,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z475,(R Z4855 u8 8),Z475,Z475⟩,⟨(R u91 Z1390 91),Z6234,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z7387,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3207⟩,⟨⟨Z710,(R Z5066 u14 14),Z710,Z710⟩,⟨(R u27 Z1558 27),Z6671,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7700,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3327⟩,⟨⟨Z830,(R Z5452 u22 22),Z830,Z830⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6804 u4 4) u68 68),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2833,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4659,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1230,(R (R Z5986 u4 4) u68 68),Z1230,Z1230⟩,⟨(R u37 Z2285 37),Z7180,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z511,(R Z4900 u8 8),Z511,Z511⟩,⟨(R u91 Z1424 91),Z6348,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2446 44),Z7456,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3258⟩,⟨⟨Z727,(R (R Z5101 u14 14) u22 22),Z727,Z727⟩,⟨(R u91 Z1596 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2684 116),Z7788,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3447⟩,⟨⟨Z933,(R Z5486 u22 22),Z933,Z933⟩,⟨(R u37 Z1969 37),(R (R Z6826 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2868,Z3754⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4750 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6019 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2353 u14 14) u38 38),Z7263,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z592,Z4933,Z592,Z592⟩,⟨(R Z1495 u85 85),(R Z6446 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2475,Z7486,Z2475,Z2475⟩,Z3275⟩,⟨⟨(R u71 Z765 71),(R Z5142 u14 14),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1641,(R (R Z6763 u4 4) u68 68),Z1641,Z1641⟩,⟨(R u101 Z2734 101),Z7834,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3522⟩,⟨⟨Z1026,Z5661,Z1026,Z1026⟩,⟨(R u121 Z2096 121),(R (R Z6857 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2895,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1143 u85 85),Z5832,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2207,Z6937,Z2207,Z2207⟩,(R u121 Z2938 121)⟩,⟨⟨Z406,(R Z4825 u8 8),Z406,Z406⟩,⟨(R u27 Z1377 27),Z6082,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2402,Z7365,Z2402,Z2402⟩,Z3194⟩,⟨⟨Z698,Z5025,Z698,Z698⟩,⟨Z1540,Z6622,Z1540,Z1540⟩,⟨Z2559,(R Z7618 u85 85),Z2559,Z2559⟩,Z3310⟩,⟨⟨Z817,Z5399,Z817,Z817⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R Z6788 u4 4) u68 68),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R Z2800 u102 102),Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4107,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1193 71),(R (R Z5961 u4 4) u68 68),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7007,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z484 u14 14),(R Z4872 u8 8),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1394,Z6282,Z1394,Z1394⟩,⟨(R Z2434 u103 103),(R Z7414 u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3211⟩,⟨⟨Z714,(R Z5077 u14 14),Z714,Z714⟩,⟨(R u27 Z1565 27),Z6703,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2587 98),Z7721,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3375⟩,⟨⟨(R u65 Z859 65),(R Z5459 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2841,Z3703⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4719,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1236,(R (R Z5996 u4 4) u68 68),Z1236,Z1236⟩,⟨(R u101 Z2307 101),Z7199,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u91 Z544 91),(R Z4904 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z6378,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,Z7462,Z2450,Z2450⟩,Z3263⟩,⟨⟨(R Z749 u7 7),(R Z5115 u14 14),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1606,(R (R Z6748 u4 4) u68 68),Z1606,Z1606⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7795,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3467⟩,⟨⟨(R u27 Z945 27),(R Z5493 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z2017 36),(R (R Z6831 u4 4) u68 68),(R u36 Z2017 36),(R u36 Z2017 36)⟩,Z2875,Z3776⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R Z4760 u8 8) u14 14),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6023 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,Z7269,Z2359,Z2359⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4954 u22 22),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1500,Z6512,Z1500,Z1500⟩,⟨(R Z2482 u108 108),Z7531,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3281⟩,⟨⟨Z777,(R Z5146 u14 14),Z777,Z777⟩,⟨Z1647,(R (R Z6767 u4 4) u68 68),Z1647,Z1647⟩,⟨Z2753,Z7842,Z2753,Z2753⟩,Z3539⟩,⟨⟨(R Z1063 u22 22),Z5722,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2112 u97 97),(R (R Z6862 u4 4) u68 68),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2899,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1147,Z5848,Z1147,Z1147⟩,⟨(R Z2220 u108 108),Z6951,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z417 1),(R Z4842 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1381 91),Z6174,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,Z7371,Z2407,Z2407⟩,Z3199⟩,⟨⟨Z702,Z5038,Z702,Z702⟩,⟨Z1545,Z6627,Z1545,Z1545⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z7630 u85 85),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3314⟩,⟨⟨Z821,(R Z5431 u22 22),Z821,Z821⟩,⟨Z1765,(R (R (R Z6793 u4 4) u68 68) u85 85),Z1765,Z1765⟩,(R Z2805 u102 102),Z3644⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4175 u14 14),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1206,(R (R Z5970 u4 4) u68 68),Z1206,Z1206⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7013,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z495,(R Z4882 u8 8),Z495,Z495⟩,⟨(R u27 Z1398 27),Z6306,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,(R Z7422 u85 85),Z2438,Z2438⟩,Z3234⟩,⟨⟨Z718,(R (R Z5090 u14 14) u22 22),Z718,Z718⟩,⟨(R u27 Z1572 27),(R (R Z6716 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2621 116),Z7771,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3413⟩,⟨⟨Z898,(R Z5463 u22 22),Z898,Z898⟩,⟨(R u37 Z1883 37),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2855 u103 103),Z3742⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R Z4737 u8 8),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1240,(R (R Z6000 u4 4) u68 68),Z1240,Z1240⟩,⟨(R u101 Z2316 101),Z7212,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z554 91),(R Z4912 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1455,(R Z6406 u85 85),Z1455,Z1455⟩,⟨(R u44 Z2454 44),Z7467,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3267⟩,⟨⟨Z753,(R Z5125 u14 14),Z753,Z753⟩,⟨Z1622,(R (R Z6752 u4 4) u68 68),Z1622,Z1622⟩,⟨(R u37 Z2703 37),Z7806,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3475⟩,⟨⟨(R u91 Z977 91),(R Z5507 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R Z6837 u4 4) u68 68),(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,Z2887,Z3810⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),(R Z4788 u8 8),(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1329,Z6034,Z1329,Z1329⟩,⟨Z2367,Z7285,Z2367,Z2367⟩,Z3169⟩,⟨⟨(R Z639 u14 14),(R Z4959 u22 22),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1513,Z6584,Z1513,Z1513⟩,⟨(R Z2486 u108 108),Z7543,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3286⟩,⟨⟨Z796,(R Z5175 u14 14),Z796,Z796⟩,⟨Z1651,(R (R Z6773 u4 4) u68 68),Z1651,Z1651⟩,⟨(R Z2774 u38 38),Z7852,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3563⟩,⟨⟨Z1068,Z5735,Z1068,Z1068⟩,⟨(R u44 Z2129 44),(R (R Z6873 u4 4) u68 68),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u116 Z2903 116),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3991 u8 8) u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,Z5852,Z1152,Z1152⟩,⟨(R u44 Z2227 44),Z6983,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z443 65),(R Z4847 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),Z6198,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z7376,Z2415,Z2415⟩,Z3203⟩,⟨⟨Z706,Z5052,Z706,Z706⟩,⟨Z1549,Z6666,Z1549,Z1549⟩,⟨(R u98 Z2577 98),Z7661,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3321⟩,⟨⟨Z826,(R Z5441 u22 22),Z826,Z826⟩,⟨Z1791,(R (R Z6798 u4 4) u68 68),Z1791,Z1791⟩,Z2827,Z3665⟩⟩,⟨⟨⟨Z88,(R Z4363 u22 22),Z88,Z88⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5981 u4 4) u68 68),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2276,Z7025,Z2276,Z2276⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z507,(R Z4887 u8 8),Z507,Z507⟩,⟨(R u27 Z1403 27),Z6326,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2442 44),Z7442,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3245⟩,⟨⟨Z722,(R (R Z5095 u14 14) u22 22),Z722,Z722⟩,⟨(R u91 Z1586 91),(R (R Z6720 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,Z7782,Z2646,Z2646⟩,Z3420⟩,⟨⟨Z920,(R Z5478 u22 22),Z920,Z920⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z6820 u4 4) u68 68),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,Z2861,Z3747⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4743 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1251,(R (R Z6010 u4 4) u68 68),Z1251,Z1251⟩,⟨Z2325,Z7239,Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨Z565,(R Z4918 u14 14),Z565,Z565⟩,⟨Z1470,(R Z6426 u85 85),Z1470,Z1470⟩,⟨Z2465,Z7478,Z2465,Z2465⟩,Z3271⟩,⟨⟨(R u71 Z759 71),(R Z5134 u14 14),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1628,(R (R Z6758 u4 4) u68 68),Z1628,Z1628⟩,⟨(R u37 Z2716 37),Z7811,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3509⟩,⟨⟨Z990,Z5568,Z990,Z990⟩,⟨(R u57 Z2070 57),(R (R Z6851 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u116 Z2891 116),Z3816⟩⟩,⟨⟨⟨(R u71 Z383 71),(R (R Z4804 u8 8) u22 22),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1350,(R Z6052 u85 85),Z1350,Z1350⟩,⟨(R Z2376 u102 102),Z7304,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3175⟩,⟨⟨Z645,(R Z4965 u22 22),Z645,Z645⟩,⟨(R (R Z1526 u14 14) u22 22),Z6596,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u121 Z2519 121),(R Z7599 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3294⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5187 u14 14),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1655,(R (R Z6778 u4 4) u68 68),Z1655,Z1655⟩,(R (R Z2779 u22 22) u38 38),Z3574⟩,⟨⟨Z1135,Z5747,Z1135,Z1135⟩,⟨(R u98 Z2152 98),(R (R Z6881 u4 4) u68 68),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z2916 57),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1140,Z5752,Z1140,Z1140⟩,⟨(R Z2166 u108 108),Z6924,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z394,(R (R Z4811 u8 8) u22 22),Z394,Z394⟩,⟨Z1357,Z6071,Z1357,Z1357⟩,⟨Z2382,Z7335,Z2382,Z2382⟩,Z3188⟩,⟨⟨(R Z668 u69 69),Z5008,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1536,Z6618,Z1536,Z1536⟩,⟨(R Z2537 u97 97),(R Z7609 u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3306⟩,⟨⟨Z811,Z5297,Z811,Z811⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6784 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2792,Z3599⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4087,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u71 Z1182 71),Z5919,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z7001,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z480 u14 14),(R Z4856 u8 8),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1391 91),Z6258,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),Z7389,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3208⟩,⟨⟨Z711,(R Z5069 u14 14),Z711,Z711⟩,⟨(R u27 Z1559 27),Z6682,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7702,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3341⟩,⟨⟨(R u1 Z836 1),(R Z5456 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z6805 u4 4) u68 68),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2834,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4667,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,(R (R Z5993 u4 4) u68 68),Z1231,Z1231⟩,⟨(R u37 Z2291 37),Z7188,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z512,(R Z4901 u8 8),Z512,Z512⟩,⟨(R u91 Z1425 91),Z6358,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2447 44),Z7458,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3259⟩,⟨⟨Z728,(R Z5104 u14 14),Z728,Z728⟩,⟨(R u91 Z1597 91),(R (R Z6728 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2688 116),Z7789,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3449⟩,⟨⟨Z934,(R Z5490 u22 22),Z934,Z934⟩,⟨(R u37 Z1970 37),(R (R Z6827 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2869,Z3756⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z4753 u8 8) u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6020 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2354 u14 14) u38 38),Z7264,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z603,(R Z4937 u22 22),Z603,Z603⟩,⟨Z1496,Z6498,Z1496,Z1496⟩,⟨Z2476,Z7487,Z2476,Z2476⟩,Z3277⟩,⟨⟨(R u71 Z768 71),(R Z5143 u14 14),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1642,(R (R Z6764 u4 4) u68 68),Z1642,Z1642⟩,⟨(R u101 Z2738 101),Z7835,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩,⟨⟨(R u116 Z1028 116),Z5692,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u121 Z2100 121),(R (R Z6858 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u116 Z2896 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1144 u85 85),Z5834,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2214,Z6938,Z2214,Z2214⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),(R Z4826 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),Z6094,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,Z7367,Z2403,Z2403⟩,Z3196⟩,⟨⟨Z699,Z5029,Z699,Z699⟩,⟨Z1541,Z6624,Z1541,Z1541⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z7620 u85 85),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3311⟩,⟨⟨Z818,Z5402,Z818,Z818⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6790 u4 4) u68 68),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R Z2802 u102 102),Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4127 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1194 71),(R (R Z5962 u4 4) u68 68),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7008,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z485 u14 14),(R Z4873 u8 8),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1395 27),Z6286,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,(R Z7415 u85 85),Z2435,Z2435⟩,Z3219⟩,⟨⟨Z715,(R Z5081 u14 14),Z715,Z715⟩,⟨(R u27 Z1566 27),Z6710,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7730,Z2594,Z2594⟩,Z3376⟩,⟨⟨(R u65 Z866 65),(R Z5460 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),(R (R (R Z6810 u4 4) u68 68) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2843,Z3727⟩⟩,⟨⟨⟨Z247,(R (R Z4733 u8 8) u14 14),Z247,Z247⟩,⟨Z1237,(R (R Z5997 u4 4) u68 68),Z1237,Z1237⟩,⟨(R u101 Z2310 101),Z7200,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z546 91),(R (R Z4906 u14 14) u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z6382,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,Z7463,Z2451,Z2451⟩,Z3264⟩,⟨⟨(R Z750 u7 7),(R Z5116 u14 14),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1608,(R (R Z6749 u4 4) u68 68),Z1608,Z1608⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7796,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3469⟩,⟨⟨(R u91 Z967 91),(R Z5503 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2019,(R (R Z6833 u4 4) u68 68),Z2019,Z2019⟩,Z2879,Z3780⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z4761 u8 8) u14 14),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6024 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z7270,Z2361,Z2361⟩,Z3158⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4955 u22 22),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1501,Z6526,Z1501,Z1501⟩,⟨(R Z2483 u108 108),Z7534,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3282⟩,⟨⟨Z783,(R Z5165 u14 14),Z783,Z783⟩,⟨Z1648,(R (R Z6768 u4 4) u68 68),Z1648,Z1648⟩,⟨Z2754,Z7846,Z2754,Z2754⟩,Z3545⟩,⟨⟨(R Z1065 u22 22),Z5725,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2117,(R (R Z6869 u4 4) u68 68),Z2117,Z2117⟩,Z2900,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1148,Z5849,Z1148,Z1148⟩,⟨(R Z2221 u108 108),(R Z6962 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),(R Z4843 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1382 91),Z6178,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2409,Z7372,Z2409,Z2409⟩,Z3200⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨Z1546,Z6628,Z1546,Z1546⟩,⟨(R u116 Z2568 116),(R Z7631 u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3315⟩,⟨⟨Z823,(R Z5432 u22 22),Z823,Z823⟩,⟨(R u36 Z1770 36),(R (R Z6794 u4 4) u68 68),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2806,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4181 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1208,(R (R Z5972 u4 4) u68 68),Z1208,Z1208⟩,⟨(R u44 Z2242 44),Z7014,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z500,(R Z4883 u8 8),Z500,Z500⟩,⟨(R u27 Z1399 27),Z6318,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,Z7426,Z2439,Z2439⟩,Z3236⟩,⟨⟨Z719,(R (R Z5091 u14 14) u22 22),Z719,Z719⟩,⟨(R u91 Z1580 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2623 116),Z7773,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3415⟩,⟨⟨(R Z906 u22 22),(R Z5473 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1885 37),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2856 u103 103),Z3743⟩⟩,⟨⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R Z4738 u8 8),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1241,(R (R Z6006 u4 4) u68 68),Z1241,Z1241⟩,⟨(R u101 Z2317 101),(R Z7218 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),(R Z4913 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1461,(R Z6414 u85 85),Z1461,Z1461⟩,⟨Z2455,Z7474,Z2455,Z2455⟩,Z3268⟩,⟨⟨Z754,(R Z5126 u14 14),Z754,Z754⟩,⟨Z1623,(R (R Z6753 u4 4) u68 68),Z1623,Z1623⟩,⟨(R u37 Z2706 37),Z7807,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3491⟩,⟨⟨(R u91 Z979 91),(R Z5508 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R Z6838 u4 4) u68 68),(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩,Z2888,Z3811⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4800 u8 8) u22 22),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1330,Z6038,Z1330,Z1330⟩,⟨Z2368,Z7298,Z2368,Z2368⟩,Z3172⟩,⟨⟨(R Z640 u14 14),(R Z4962 u22 22),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R (R Z1521 u14 14) u22 22),Z6590,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R Z2487 u108 108),Z7544,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3288⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5176 u14 14),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1652,(R (R Z6774 u4 4) u68 68),Z1652,Z1652⟩,(R (R Z2776 u22 22) u38 38),Z3564⟩,⟨⟨Z1132,Z5736,Z1132,Z1132⟩,⟨(R u44 Z2130 44),(R (R Z6875 u4 4) u68 68),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u116 Z2904 116),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z5869,Z1161,Z1161⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6986,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),(R Z4848 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z6210,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7383,Z2418,Z2418⟩,Z3204⟩,⟨⟨Z707,Z5053,Z707,Z707⟩,⟨Z1550,Z6667,Z1550,Z1550⟩,⟨(R u116 Z2578 116),Z7665,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3323⟩,⟨⟨Z827,(R Z5443 u22 22),Z827,Z827⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z6800 u4 4) u68 68),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z2828,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4395,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z5982 u4 4) u68 68),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u37 Z2278 37),Z7026,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z508,(R Z4888 u8 8),Z508,Z508⟩,⟨(R u91 Z1421 91),Z6330,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z7443,Z2443,Z2443⟩,Z3246⟩,⟨⟨Z723,(R (R Z5098 u14 14) u22 22),Z723,Z723⟩,⟨(R u91 Z1590 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2674 116),Z7784,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3441⟩,⟨⟨Z927,(R Z5481 u22 22),Z927,Z927⟩,⟨(R u37 Z1959 37),(R (R Z6821 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2862,Z3749⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4744 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1252,(R (R Z6011 u4 4) u68 68),Z1252,Z1252⟩,⟨Z2329,Z7257,Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨(R u44 Z569 44),(R Z4919 u14 14),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1476,(R Z6430 u85 85),Z1476,Z1476⟩,⟨Z2469,Z7480,Z2469,Z2469⟩,Z3272⟩,⟨⟨Z760,(R Z5136 u14 14),Z760,Z760⟩,⟨Z1630,(R (R Z6759 u4 4) u68 68),Z1630,Z1630⟩,⟨(R u37 Z2719 37),Z7815,(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3517⟩,⟨⟨(R Z1011 u52 52),Z5571,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u57 Z2083 57),(R (R Z6853 u4 4) u68 68),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u116 Z2892 116),Z3817⟩⟩,⟨⟨⟨(R u71 Z387 71),(R (R Z4805 u8 8) u22 22),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1352,Z6058,Z1352,Z1352⟩,⟨(R Z2377 u102 102),Z7305,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3178⟩,⟨⟨Z647,Z4984,Z647,Z647⟩,⟨Z1531,Z6598,Z1531,Z1531⟩,⟨(R u121 Z2523 121),(R Z7600 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3298⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z5188 u14 14),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1656,(R (R Z6779 u4 4) u68 68),Z1656,Z1656⟩,Z2781,Z3575⟩,⟨⟨Z1136,Z5748,Z1136,Z1136⟩,⟨(R u98 Z2160 98),(R (R Z6882 u4 4) u68 68),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2929 57),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,Z5811,Z1141,Z1141⟩,⟨Z2170,Z6930,Z2170,Z2170⟩,(R u121 Z2934 121)⟩,⟨⟨Z395,(R (R Z4812 u8 8) u22 22),Z395,Z395⟩,⟨Z1358,Z6072,Z1358,Z1358⟩,⟨Z2389,Z7344,Z2389,Z2389⟩,Z3192⟩,⟨⟨(R Z669 u69 69),Z5010,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1537,Z6619,Z1537,Z1537⟩,⟨Z2541,(R Z7610 u85 85),Z2541,Z2541⟩,Z3307⟩,⟨⟨Z812,Z5307,Z812,Z812⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6785 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2794,Z3602⟩⟩,⟨⟨⟨Z35,Z4093,Z35,Z35⟩,⟨Z1183,(R (R Z5954 u4 4) u68 68),Z1183,Z1183⟩,⟨(R u44 Z2235 44),Z7004,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z481 u14 14),(R Z4857 u8 8),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1392 91),Z6262,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2432 u103 103),Z7395,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3209⟩,⟨⟨Z712,(R Z5074 u14 14),Z712,Z712⟩,⟨(R u27 Z1560 27),Z6686,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2584 98),Z7703,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3372⟩,⟨⟨(R u1 Z842 1),(R Z5457 u22 22),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),(R (R (R Z6806 u4 4) u68 68) u85 85),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52)⟩,Z2836,Z3694⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4671,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1233,(R (R Z5994 u4 4) u68 68),Z1233,Z1233⟩,⟨Z2299,Z7194,Z2299,Z2299⟩,Z3052⟩,⟨⟨(R u27 Z518 27),(R Z4902 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),Z6366,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2448 44),Z7459,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3260⟩,⟨⟨Z734,(R Z5108 u14 14),Z734,Z734⟩,⟨(R u91 Z1598 91),(R (R Z6729 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7790,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3463⟩,⟨⟨Z935,(R Z5491 u22 22),Z935,Z935⟩,⟨(R u37 Z1972 37),(R (R Z6828 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2873,Z3757⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4756 u8 8) u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6021 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2355 u14 14) u38 38),Z7266,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z612 u68 68),Z4948,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1498 u85 85),Z6500,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2477,(R Z7493 u85 85),Z2477,Z2477⟩,Z3278⟩,⟨⟨(R u71 Z770 71),(R Z5144 u14 14),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1643,(R (R Z6765 u4 4) u68 68),Z1643,Z1643⟩,⟨(R u101 Z2740 101),Z7836,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3525⟩,⟨⟨(R u116 Z1033 116),Z5718,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u121 Z2102 121),(R (R Z6860 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u116 Z2897 116),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1145 u85 85),Z5842,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2217 u108 108),Z6941,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z411 1),(R Z4827 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z6098,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z7368,Z2404,Z2404⟩,Z3197⟩,⟨⟨Z700,Z5032,Z700,Z700⟩,⟨Z1542,Z6625,Z1542,Z1542⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z7622 u85 85),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3312⟩,⟨⟨Z819,(R Z5419 u22 22),Z819,Z819⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z6791 u4 4) u68 68),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R Z2803 u102 102),Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4131 u14 14) u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u85 85),(R (R Z5963 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2239 44),Z7010,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z489,(R Z4875 u8 8),Z489,Z489⟩,⟨(R u27 Z1396 27),Z6294,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2436 44),(R Z7420 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3232⟩,⟨⟨Z716,(R Z5084 u14 14),Z716,Z716⟩,⟨(R u27 Z1570 27),(R (R Z6714 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2616 u52 52),Z7732,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3378⟩,⟨⟨(R Z878 u85 85),(R Z5461 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1881 37),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2847,Z3733⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4735 u8 8),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1238,(R (R Z5998 u4 4) u68 68),Z1238,Z1238⟩,⟨(R u101 Z2311 101),Z7201,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨(R u91 Z548 91),(R Z4908 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z6394,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2452 44),Z7465,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3265⟩,⟨⟨Z751,(R Z5120 u14 14),Z751,Z751⟩,⟨Z1620,(R (R Z6750 u4 4) u68 68),Z1620,Z1620⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7803,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3470⟩,⟨⟨(R u91 Z971 91),(R Z5505 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6834 u4 4) u68 68),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2882 u52 52),Z3786⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R Z4764 u8 8) u14 14),(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1307,(R (R Z6026 u4 4) u68 68),Z1307,Z1307⟩,⟨Z2362,Z7271,Z2362,Z2362⟩,Z3160⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4957 u22 22),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1504,Z6578,Z1504,Z1504⟩,⟨(R Z2484 u108 108),Z7540,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3283⟩,⟨⟨Z784,(R Z5170 u14 14),Z784,Z784⟩,⟨Z1649,(R (R Z6770 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2755,Z7847,Z2755,Z2755⟩,Z3546⟩,⟨⟨(R Z1066 u22 22),Z5730,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u44 Z2118 44),(R (R Z6871 u4 4) u68 68),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2901,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3888,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1149,Z5850,Z1149,Z1149⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6963 u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z437 65),(R Z4844 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),(R Z6182 u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z7374,Z2412,Z2412⟩,Z3201⟩,⟨⟨Z704,Z5041,Z704,Z704⟩,⟨Z1547,Z6654,Z1547,Z1547⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7652,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3316⟩,⟨⟨Z824,(R Z5436 u22 22),Z824,Z824⟩,⟨(R u36 Z1771 36),(R (R Z6795 u4 4) u68 68),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2808,Z3661⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4183 u14 14),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1210,(R (R Z5974 u4 4) u68 68),Z1210,Z1210⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7015,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z501,(R Z4885 u8 8),Z501,Z501⟩,⟨(R u27 Z1401 27),Z6319,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2440 44),Z7435,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3237⟩,⟨⟨Z720,(R (R Z5093 u14 14) u22 22),Z720,Z720⟩,⟨(R u91 Z1584 91),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2626 116),Z7774,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3417⟩,⟨⟨(R Z908 u22 22),(R Z5474 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6817 u4 4) u68 68) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2857 u103 103),Z3745⟩⟩,⟨⟨⟨Z287,(R Z4740 u8 8),Z287,Z287⟩,⟨Z1244,(R (R Z6008 u4 4) u68 68),Z1244,Z1244⟩,⟨(R u101 Z2320 101),(R Z7219 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),(R Z4914 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1467,(R Z6418 u85 85),Z1467,Z1467⟩,⟨Z2463,Z7476,Z2463,Z2463⟩,Z3269⟩,⟨⟨(R u71 Z755 71),(R Z5127 u14 14),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1626,(R (R Z6755 u4 4) u68 68),Z1626,Z1626⟩,⟨(R u37 Z2708 37),Z7809,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3495⟩,⟨⟨(R u91 Z980 91),Z5535,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R Z6848 u4 4) u68 68),(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩,Z2889,Z3813⟩⟩,⟨⟨⟨(R u71 Z381 71),(R (R Z4801 u8 8) u22 22),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1345,Z6042,Z1345,Z1345⟩,⟨Z2371,Z7299,Z2371,Z2371⟩,Z3173⟩,⟨⟨(R Z642 u14 14),(R Z4963 u22 22),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R (R Z1524 u14 14) u22 22),Z6592,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u57 Z2490 57),(R Z7579 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5177 u14 14),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1653,(R (R Z6776 u4 4) u68 68),Z1653,Z1653⟩,(R (R Z2777 u22 22) u38 38),Z3566⟩,⟨⟨Z1133,Z5737,Z1133,Z1133⟩,⟨(R u98 Z2148 98),(R (R Z6876 u4 4) u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2905,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4007 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1173 u7 7),Z5870,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6989,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z455,(R Z4852 u8 8),Z455,Z455⟩,⟨(R u91 Z1388 91),Z6214,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,Z7385,Z2421,Z2421⟩,Z3205⟩,⟨⟨Z708,(R (R Z5058 u14 14) u22 22),Z708,Z708⟩,⟨Z1551,Z6669,Z1551,Z1551⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7697,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3325⟩,⟨⟨Z828,(R Z5447 u22 22),Z828,Z828⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z6801 u4 4) u68 68),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,Z2829,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4539,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5983 u4 4) u68 68),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u37 Z2281 37),Z7029,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z509,(R Z4898 u8 8),Z509,Z509⟩,⟨(R u91 Z1422 91),Z6338,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,Z7453,Z2444,Z2444⟩,Z3247⟩,⟨⟨Z724,(R (R Z5099 u14 14) u22 22),Z724,Z724⟩,⟨(R u91 Z1591 91),(R (R Z6723 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2675 116),Z7785,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3443⟩,⟨⟨Z931,(R Z5484 u22 22),Z931,Z931⟩,⟨(R u37 Z1960 37),(R (R Z6823 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2863,Z3750⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z4747 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1253,(R (R Z6017 u4 4) u68 68),Z1253,Z1253⟩,⟨(R Z2350 u38 38),Z7260,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u44 Z578 44),(R Z4920 u14 14),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1483,(R Z6438 u85 85),Z1483,Z1483⟩,⟨Z2470,Z7481,Z2470,Z2470⟩,Z3273⟩,⟨⟨(R u71 Z761 71),(R Z5140 u14 14),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1632,(R (R Z6761 u4 4) u68 68),Z1632,Z1632⟩,⟨(R u101 Z2729 101),Z7816,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3519⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5587,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z2086,(R (R Z6854 u4 4) u68 68),Z2086,Z2086⟩,Z2893,Z3820⟩⟩,⟨⟨⟨(R u71 Z388 71),(R (R Z4806 u8 8) u22 22),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1354,Z6066,Z1354,Z1354⟩,⟨(R Z2379 u102 102),Z7306,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3180⟩,⟨⟨Z648,Z4987,Z648,Z648⟩,⟨Z1533,Z6605,Z1533,Z1533⟩,⟨(R u121 Z2525 121),(R Z7602 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3303⟩,⟨⟨Z805,(R Z5191 u14 14),Z805,Z805⟩,⟨Z1657,(R (R (R Z6780 u4 4) u68 68) u85 85),Z1657,Z1657⟩,Z2784,Z3589⟩,⟨⟨Z1137,Z5749,Z1137,Z1137⟩,⟨(R u98 Z2161 98),(R (R Z6883 u4 4) u68 68),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2930 121),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1142 u85 85),Z5812,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2175 44),Z6935,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z405 u68 68),(R Z4822 u8 8),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u27 Z1363 27),Z6078,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2394,Z7362,Z2394,Z2394⟩,Z3193⟩,⟨⟨(R Z670 u69 69),Z5022,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1539,Z6620,Z1539,Z1539⟩,⟨Z2548,(R Z7611 u85 85),Z2548,Z2548⟩,Z3309⟩,⟨⟨Z814,(R Z5316 u22 22),Z814,Z814⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R Z6787 u4 4) u68 68),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,Z2797,Z3603⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4095,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1184 71),(R (R Z5956 u4 4) u68 68),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2236 44),Z7006,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z482 u14 14),(R Z4858 u8 8),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1393 91),Z6264,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),Z7396,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3210⟩,⟨⟨Z713,(R Z5076 u14 14),Z713,Z713⟩,⟨(R u27 Z1564 27),Z6701,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2586 98),Z7704,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3373⟩,⟨⟨(R u1 Z849 1),(R Z5458 u22 22),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u37 Z1878 37),(R (R (R Z6807 u4 4) u68 68) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2839,Z3696⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4711,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1235,(R (R Z5995 u4 4) u68 68),Z1235,Z1235⟩,⟨(R u101 Z2304 101),Z7197,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u91 Z541 91),(R Z4903 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z6370,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,Z7460,Z2449,Z2449⟩,Z3262⟩,⟨⟨Z737,(R Z5111 u14 14),Z737,Z737⟩,⟨Z1603,(R (R Z6730 u4 4) u68 68),Z1603,Z1603⟩,⟨(R u116 Z2695 116),Z7794,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3465⟩,⟨⟨(R u27 Z941 27),(R Z5492 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2011,(R (R Z6830 u4 4) u68 68),Z2011,Z2011⟩,Z2874,Z3763⟩⟩,⟨⟨⟨(R u71 Z334 71),(R (R Z4757 u8 8) u14 14),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6022 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2356,Z7267,Z2356,Z2356⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4953 u22 22),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1499 u85 85),Z6510,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2481,Z7504,Z2481,Z2481⟩,Z3279⟩,⟨⟨Z773,(R Z5145 u14 14),Z773,Z773⟩,⟨Z1646,(R (R (R Z6766 u4 4) u68 68) u85 85),Z1646,Z1646⟩,⟨(R Z2748 u85 85),Z7840,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3536⟩,⟨⟨(R Z1036 u68 68),Z5721,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u121 Z2106 121),(R (R Z6861 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u116 Z2898 116),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1146 u85 85),Z5847,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2219 u108 108),Z6944,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z415 1),(R Z4838 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1380 91),Z6170,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z7369,Z2406,Z2406⟩,Z3198⟩,⟨⟨Z701,Z5035,Z701,Z701⟩,⟨Z1543,Z6626,Z1543,Z1543⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7624 u85 85),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3313⟩,⟨⟨Z820,(R Z5427 u22 22),Z820,Z820⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6792 u4 4) u68 68),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R Z2804 u102 102),Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4147 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R Z5966 u4 4) u68 68),Z1201,Z1201⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7011,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z492,(R Z4876 u8 8),Z492,Z492⟩,⟨(R u27 Z1397 27),(R Z6298 u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2437,(R Z7421 u85 85),Z2437,Z2437⟩,Z3233⟩,⟨⟨Z717,(R (R Z5089 u14 14) u22 22),Z717,Z717⟩,⟨(R u27 Z1571 27),(R (R Z6715 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2618 u52 52),Z7770,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3380⟩,⟨⟨Z883,(R Z5462 u22 22),Z883,Z883⟩,⟨(R u37 Z1882 37),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2853 u103 103),Z3739⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4736 u8 8) u22 22),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1239,(R (R Z5999 u4 4) u68 68),Z1239,Z1239⟩,⟨(R u101 Z2313 101),Z7207,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R Z4910 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z6398,Z1447,Z1447⟩,⟨(R u44 Z2453 44),Z7466,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3266⟩,⟨⟨(R u71 Z752 71),(R Z5123 u14 14),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1621,(R (R (R Z6751 u4 4) u68 68) u85 85),Z1621,Z1621⟩,⟨Z2700,Z7805,Z2700,Z2700⟩,Z3472⟩,⟨⟨(R u91 Z973 91),(R Z5506 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2057,(R (R Z6836 u4 4) u68 68),Z2057,Z2057⟩,(R u116 Z2886 116),Z3787⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),(R Z4787 u8 8),(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨Z1324,(R (R Z6028 u4 4) u68 68),Z1324,Z1324⟩,⟨Z2365,Z7284,Z2365,Z2365⟩,Z3166⟩,⟨⟨Z618,(R Z4958 u22 22),Z618,Z618⟩,⟨Z1507,Z6582,Z1507,Z1507⟩,⟨Z2485,Z7541,Z2485,Z2485⟩,Z3284⟩,⟨⟨Z787,(R Z5174 u14 14),Z787,Z787⟩,⟨Z1650,(R (R Z6771 u4 4) u68 68),Z1650,Z1650⟩,⟨Z2764,Z7848,Z2764,Z2764⟩,Z3550⟩,⟨⟨(R Z1067 u22 22),Z5734,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2124,(R (R Z6872 u4 4) u68 68),Z2124,Z2124⟩,(R u116 Z2902 116),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3979 u8 8) u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1150,Z5851,Z1150,Z1150⟩,⟨(R u44 Z2226 44),Z6974,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2946⟩,⟨⟨(R u65 Z441 65),(R Z4845 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),Z6190,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7375,Z2414,Z2414⟩,Z3202⟩,⟨⟨Z705,Z5051,Z705,Z705⟩,⟨Z1548,Z6665,Z1548,Z1548⟩,⟨(R u116 Z2571 116),Z7655,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3317⟩,⟨⟨Z825,(R Z5439 u22 22),Z825,Z825⟩,⟨Z1782,(R (R Z6797 u4 4) u68 68),Z1782,Z1782⟩,Z2824,Z3663⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4343 u22 22),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1219,(R (R (R Z5978 u4 4) u68 68) u85 85),Z1219,Z1219⟩,⟨(R u44 Z2246 44),Z7022,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z506,(R Z4886 u8 8),Z506,Z506⟩,⟨(R u27 Z1402 27),Z6320,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2441 44),Z7438,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3240⟩,⟨⟨Z721,(R (R Z5094 u14 14) u22 22),Z721,Z721⟩,⟨(R u91 Z1585 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2630 116),Z7775,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3418⟩,⟨⟨Z913,(R Z5477 u22 22),Z913,Z913⟩,⟨(R u101 Z1901 101),(R (R Z6818 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2859,Z3746⟩⟩,⟨⟨⟨Z290,(R Z4742 u8 8),Z290,Z290⟩,⟨Z1249,(R (R Z6009 u4 4) u68 68),Z1249,Z1249⟩,⟨(R u101 Z2322 101),Z7230,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z558 91),(R Z4917 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1469,(R Z6420 u85 85),Z1469,Z1469⟩,⟨Z2464,Z7477,Z2464,Z2464⟩,Z3270⟩,⟨⟨(R u71 Z758 71),(R Z5131 u14 14),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1627,(R (R Z6756 u4 4) u68 68),Z1627,Z1627⟩,⟨(R u37 Z2710 37),Z7810,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3508⟩,⟨⟨Z989,Z5541,Z989,Z989⟩,⟨(R (R Z2061 u102 102) u103 103),(R (R Z6850 u4 4) u68 68),(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,(R u116 Z2890 116),Z3814⟩⟩,⟨⟨⟨(R u71 Z382 71),(R (R Z4802 u8 8) u22 22),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1347,(R Z6050 u85 85),Z1347,Z1347⟩,⟨Z2374,Z7302,Z2374,Z2374⟩,Z3174⟩,⟨⟨(R Z643 u14 14),(R Z4964 u22 22),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R (R Z1525 u14 14) u22 22),Z6594,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u121 Z2516 121),(R Z7597 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292⟩,⟨⟨(R Z800 u14 14),(R Z5179 u14 14),(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1654,(R (R Z6777 u4 4) u68 68),Z1654,Z1654⟩,(R (R Z2778 u22 22) u38 38),Z3572⟩,⟨⟨Z1134,Z5745,Z1134,Z1134⟩,⟨Z2150,(R (R Z6877 u4 4) u68 68),Z2150,Z2150⟩,Z2909,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4021 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1174 u7 7),Z5871,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6990,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z459,(R Z4853 u8 8),Z459,Z459⟩,⟨(R u91 Z1389 91),Z6226,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,Z7386,Z2424,Z2424⟩,Z3206⟩,⟨⟨Z709,(R Z5062 u14 14),Z709,Z709⟩,⟨Z1552,Z6670,Z1552,Z1552⟩,⟨(R u116 Z2580 116),Z7699,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3326⟩,⟨⟨Z829,(R Z5450 u22 22),Z829,Z829⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z6803 u4 4) u68 68),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2830,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4657,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1229,(R (R Z5984 u4 4) u68 68),Z1229,Z1229⟩,⟨(R u37 Z2284 37),Z7034,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z510,(R Z4899 u8 8),Z510,Z510⟩,⟨(R u91 Z1423 91),Z6346,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,Z7455,Z2445,Z2445⟩,Z3251⟩,⟨⟨Z725,(R (R Z5100 u14 14) u22 22),Z725,Z725⟩,⟨(R u91 Z1592 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2678 116),Z7786,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3446⟩,⟨⟨Z932,(R Z5485 u22 22),Z932,Z932⟩,⟨(R u37 Z1961 37),(R (R Z6824 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2867,Z3752⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z4748 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1254,(R (R Z6018 u4 4) u68 68),Z1254,Z1254⟩,⟨(R (R Z2351 u14 14) u38 38),Z7262,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 Z581 44),(R Z4922 u22 22),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1494 u85 85),(R Z6442 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2471,Z7482,Z2471,Z2471⟩,Z3274⟩,⟨⟨(R u71 Z764 71),(R Z5141 u14 14),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1640,(R (R Z6762 u4 4) u68 68),Z1640,Z1640⟩,⟨(R u101 Z2732 101),Z7817,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3521⟩,⟨⟨(R u116 Z1022 116),Z5637,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u121 Z2093 121),(R (R Z6855 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2894,Z3822⟩⟩,⟨⟨⟨(R u71 Z389 71),(R (R Z4809 u8 8) u22 22),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1355,Z6068,Z1355,Z1355⟩,⟨(R Z2380 u102 102),Z7312,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3181⟩,⟨⟨(R Z665 u69 69),Z4995,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1534,Z6607,Z1534,Z1534⟩,⟨(R u121 Z2529 121),(R Z7606 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3304⟩,⟨⟨Z806,(R Z5211 u22 22),Z806,Z806⟩,⟨Z1658,(R (R Z6781 u4 4) u68 68),Z1658,Z1658⟩,Z2788,Z3596⟩,⟨⟨Z1138,Z5750,Z1138,Z1138⟩,⟨Z2162,Z6909,Z2162,Z2162⟩,(R u121 Z2931 121),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27383 ok27383)
