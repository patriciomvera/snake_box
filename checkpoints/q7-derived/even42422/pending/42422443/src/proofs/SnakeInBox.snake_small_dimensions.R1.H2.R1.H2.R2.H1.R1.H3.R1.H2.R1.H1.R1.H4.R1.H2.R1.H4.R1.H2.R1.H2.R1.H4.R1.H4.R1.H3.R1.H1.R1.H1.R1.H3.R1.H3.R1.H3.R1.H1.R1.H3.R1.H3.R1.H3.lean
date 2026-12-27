import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s35209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8781641079862801956934) (lf 57349)) (node (lf 1044931881915957384) (lf 117661167542358) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486466154191170060422) (lf 1144037461929738280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960547) (lf 8707655911099364409352) (lf 7449960547) (lf 7449960547))) (node (node (lf 13691617424) (lf 3277149) (lf 13691617424) (lf 13691617424)) (node (lf 132503030849681) (lf 131951999713310) (lf 132503030849681) (lf 132503030849681)) (node (lf 5704933445) (lf 131956697792612) (lf 5704933445) (lf 5704933445)) (node (lf 141303419363505) (lf 7231970438291049119770) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302635278472) (lf 107214061830190) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751532957909018) (lf 138554572406908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 720660610760835098) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 9445624766435030515744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1297054836638056472) (lf 864783491928686632) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 8523341871) (lf 9150422815860589019164) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 1112511166905303108) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099733975230) (lf 8117450201319434911804) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3473719) (lf 1062971565098647632) (lf 1335443)) (node (lf 128655344107682) (lf 131955758227542) (lf 128655344107682) (lf 128655344107682)) (node (lf 876635) (lf 9297996777246626889772) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 8560172030501967134728) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 131952939237420) (lf 1466531) (lf 1466531)) (node (lf 6376054807) (lf 131956832206950) (lf 6376054807) (lf 6376054807)) (node (lf 2023651) (lf 8191246166121964421146) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 136352529252472) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 7822194189957278826520) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 135800424103968) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 9445795903220870905888) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863905425) (lf 878297596391964716) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862567457) (lf 1080989265364287516) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118798886) (lf 1153030368271532102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 1062952873400860732) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 1144039662764933220) (lf 15906349229) (lf 15906349229)) (node (lf 1679557) (lf 1135039059036438572) (lf 1679557) (lf 1679557)) (node (lf 9298240007368015970476) (lf 1152996279988125704) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670941) (lf 3391859) (lf 14295670941) (lf 14295670941)) (node (lf 1466535) (lf 963875883037933632) (lf 1466535) (lf 1466535)) (node (lf 189124053745688) (lf 1112473779482869768) (lf 189124053745688) (lf 189124053745688)) (node (lf 8389566517) (lf 7231916398394055458848) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378013) (lf 878294296783290396) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187741) (lf 1008922874964770840) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918370892693662) (lf 1062946276330856496) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 8781532981377116962864) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10773348923201055637508) (lf 131954482987054) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 9445602264933595480224) (lf 1080962877890134056) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1908841) (lf 1062971569863491678) (lf 1908841) (lf 1908841)) (node (lf 9482770506746634698944) (lf 8117459212916736180292) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110511187370119) (lf 3244363) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 1026904287588679704) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 1008922877649125440) (lf 1958095) (lf 1958095)) (node (lf 132507192058031) (lf 7305631313796454940698) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546503) (lf 3473789) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 131955623592020) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 891787500996575240) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 8781496943784004911136) (lf 991351) (lf 991351))) (node (node (lf 122606352326811) (lf 878307491057238046) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 1008898685977034780) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 1062952873400696883) (lf 15369789603) (lf 15369789603)) (node (lf 9335178535360133824700) (lf 8560280138883256778800) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 123158390063162) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 9298023796645367906344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 7231844327605877866504) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293467) (lf 8560289157077627813956) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 8781650087062056714310) (lf 90119)) (node (lf 11745468579) (lf 16107765955) (lf 11745468579) (lf 11745468579)) (node (lf 128106595147913) (lf 9371981909726180720680) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726115) (lf 7305757404690416893960) (lf 15906726115) (lf 15906726115))) (node (node (lf 11745353873) (lf 3211615) (lf 11745353873) (lf 11745353873)) (node (lf 132504104607917) (lf 864783497096069160) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330785989) (lf 136355549610104) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085498367919587504) (lf 8560136011600552755226) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590831888008332066826) (lf 107215269789760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 1144052853481914492) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218701) (lf 806241101060374560) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 1062937480238071840) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954589) (lf 963877533915988008) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 1008911880116764700) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 1062957276212330564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841401) (lf 8781532987974186729532) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 73733) (lf 3440955) (lf 1071984262045827152) (lf 73733)) (node (lf 7315267629) (lf 125359359549540) (lf 7315267629) (lf 7315267629)) (node (lf 1679555) (lf 9298023798844391161900) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 891787498379329544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3441003) (lf 1204243) (lf 1204243)) (node (lf 12685090997) (lf 954862086713409588) (lf 12685090997) (lf 12685090997)) (node (lf 122609976631447) (lf 1080990369707769956) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 990876586591518746) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998020239958042) (lf 878294296514854936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 7084360455804573614104) (lf 68723839311925) (lf 68723839311925)) (node (lf 12913288357382309134366) (lf 1112492473865175088) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 68727732019293) (lf 8117414165925346115632) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8265006124671624773776) (lf 123158389948460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241712) (lf 1008911880250982430) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777123) (lf 135804450734160) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751857) (lf 8707854098070271393852) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567662002214) (lf 1144040762276560998) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695823) (lf 9297996781644673400884) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 8781641045777941495816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 116560313417874) (lf 3375481) (lf 116560313417874) (lf 116560313417874)) (node (lf 2023615) (lf 131954281414720) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 806241099449761800) (lf 6241869907) (lf 6241869907)) (node (lf 16980582645) (lf 8191147090228696973344) (lf 16980582645) (lf 16980582645))) (node (node (lf 1548445) (lf 954870333855924252) (lf 1548445) (lf 1548445)) (node (lf 139100906021045) (lf 1117015863091724312) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 1071955129416925232) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224719085) (lf 8191246178216592326704) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154452519) (lf 109964250480692) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 7084387486198430908456) (lf 565315) (lf 565315)) (node (lf 66527500738601) (lf 6493947543058389352456) (lf 66527500738601) (lf 66527500738601)) (node (lf 3416479) (lf 8781541999571487998020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3178833) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 783712106733486108) (lf 35737416622121) (lf 35737416622121)) (node (lf 22549241934) (lf 131956429291584) (lf 22549241934) (lf 22549241934)) (node (lf 140203773485231) (lf 8560009910810986151962) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 16107962512) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 135798813491208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2040055) (lf 8117450185926272122912) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 131954482855966) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697948) (lf 9297915703657241051164) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693667) (lf 1071960077420576828) (lf 7315693667) (lf 7315693667)) (node (lf 70927023726655) (lf 8560289146082511536176) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 3288670217) (lf 1144021520219095098) (lf 3288670217) (lf 3288670217)) (node (lf 1026932878649893058) (lf 1035937876733116456) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835899593) (lf 8191075019440519381000) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 8781695121958818873412) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 9445795924111591833670) (lf 286731)) (node (lf 15772000419) (lf 123159530987604) (lf 15772000419) (lf 15772000419)) (node (lf 1044945627757707400) (lf 9372062974519473537064) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846282987) (lf 8560136001704948105224) (lf 16846282987) (lf 16846282987))) (node (node (lf 113261375783046) (lf 3514795) (lf 113261375783046) (lf 113261375783046)) (node (lf 132503030800529) (lf 1035920282936459304) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804037) (lf 1117015867118256212) (lf 14832804037) (lf 14832804037)) (node (lf 1007715) (lf 882790194729222170) (lf 1007715) (lf 1007715))) (node (node (lf 120409073885339) (lf 15033565195) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026805) (lf 6641539518842936737816) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 882793495881351200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 8707854082677108604960) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954577) (lf 131952669949963) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819226783) (lf 9298023790048298139676) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 108863664291910) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1729453183866994808) (lf 8191246184813662093372) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 1543577607) (lf 3178813) (lf 1153052355081388112) (lf 1543577607)) (node (lf 1450157) (lf 16107962563) (lf 1450157) (lf 1450157)) (node (lf 1794255) (lf 7896161321232462676012) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 8707754990291166740488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1728659) (lf 3260781) (lf 1728659) (lf 1728659)) (node (lf 516135) (lf 1135006071808557108) (lf 516135) (lf 516135)) (node (lf 1108003719927611542) (lf 1117024664285020260) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 1071941381092147226) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286299) (lf 123158389784600) (lf 1286299) (lf 1286299)) (node (lf 68723570810909) (lf 1080962876816392216) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 1112496871911751728) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889361469) (lf 8781496952580097933360) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1368227) (lf 131952938606636) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 1008900885805629480) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 129754385449040) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224555201) (lf 8707863105269526151228) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188963496369373188) (lf 3162439) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040468655) (lf 139654084452478) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1135030263480287284) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182222) (lf 9445732839631948070920) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 116561655496788) (lf 1515577) (lf 1515577)) (node (lf 8255168603) (lf 846775145363636232) (lf 8255168603) (lf 8255168603)) (node (lf 16980549861) (lf 9445525687243228184608) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 1026927927893983260) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 900806797361922076) (lf 106115557138605) (lf 106115557138605)) (node (lf 1153045214564941984) (lf 1112496872717058108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224522429) (lf 9445624775231123537968) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745435815) (lf 1035935128759353396) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 9297996775047603634216) (lf 1614019) (lf 1614019)) (node (lf 132506789404901) (lf 693629114774667272) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211529) (lf 1062957271447371844) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812294652502150) (lf 3293521) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369129474381430824) (lf 1026906486611935260) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107619411) (lf 1117024661869101120) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 7231916395095520575514) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3825410057) (lf 3277185) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 131956697333860) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846287716436) (lf 1044933528968298504) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2039929) (lf 8781532972581023940640) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 878296496611885096) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 900815593455075356) (lf 4362592315) (lf 4362592315)) (node (lf 7047258181) (lf 1153057306910392380) (lf 7047258181) (lf 7047258181)) (node (lf 115457138711704186634616894) (lf 8707908134668730171440) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31339370061833) (lf 123158390112320) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027736550504854511682) (lf 1080980470076440616) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803241) (lf 9445453616455050592264) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211553) (lf 999907975236288582) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 1062970465587003472) (lf 77978150488493595035746308)) (node (lf 15772115107) (lf 1135023667417153620) (lf 15772115107) (lf 15772115107)) (node (lf 745551) (lf 1008905284120641580) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 1319057) (lf 3539301) (lf 1319057) (lf 1319057)) (node (lf 417827) (lf 1144006673993547816) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 1080990368768245846) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8707745992987516633114) (lf 2007267) (lf 2007267))) (node (node (lf 981871590655615122) (lf 126456924602470) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504365) (lf 7895963151853741735960) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 891800695136108576) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 8781650066171335786528) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677893777) (lf 1116985074618228776) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 1144024266984898588) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 1062958375723958342) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002361) (lf 9445624781828193304636) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 8781713149551467921500) (lf 4765048839)) (node (lf 1941677) (lf 1035953271707844708) (lf 1941677) (lf 1941677)) (node (lf 1925339) (lf 1026943871886327852) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 999873890375827464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957907) (lf 3285391) (lf 12147957907) (lf 12147957907)) (node (lf 1515687) (lf 123157785739322) (lf 1515687) (lf 1515687)) (node (lf 5839167513) (lf 1144050660901109880) (lf 5839167513) (lf 5839167513)) (node (lf 8121131093) (lf 8707863086577828479002) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345243) (lf 1116999920173121560) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 1008911879848329240) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194702) (lf 135801497845808) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419772) (lf 8117450194722365145136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6778429481) (lf 1144021519279570988) (lf 6778429481) (lf 6778429481)) (node (lf 141300197695649) (lf 9297933724652820332584) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 140749501890640) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303419248833) (lf 9445777904215524180028) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1188972293469052932) (lf 3293511) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16040452263) (lf 810731505474502680) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 8486529196882861523002) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 9445795890026731372552) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893319) (lf 3375485) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 16107765904) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 882803942382665736) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 8117414157129253093408) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915351) (lf 1134992876326379548) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472877) (lf 6641584557038233780252) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181475939) (lf 135802303152188) (lf 7181475939) (lf 7181475939)) (node (lf 9445872513900345131228) (lf 1062946276331094064) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503515811) (lf 1144021519816441908) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 7896071247040891846696) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 8707556831907562078216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 8560280149878373056580) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13758603409) (lf 3277145) (lf 13758603409) (lf 13758603409)) (node (lf 106114751783081) (lf 1144000076923781148) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 1135024767264325718) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 8191147086930162090010) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805780617) (lf 107212853870620) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 131956831551590) (lf 1531963) (lf 1531963)) (node (lf 1567320846287667228) (lf 1112518859460280328) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1153058410315284712) (lf 8191246169420499304480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342749213) (lf 837761893560287243) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 900822190524940316) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 107764152664132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887647) (lf 9445795912016963928112) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 101716705222793) (lf 1116999922857476160) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768159698950) (lf 1026943871617892392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150634525732254580904) (lf 792708306576998408) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326241) (lf 1153030364848586822) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 9445723866517553774662) (lf 90117)) (node (lf 1044936279962468488) (lf 15034024131) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466157489704943750) (lf 1080989266169593896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255299691) (lf 8781442887394336833544) (lf 8255299691) (lf 8255299691))) (node (node (lf 13691617436) (lf 3293533) (lf 13691617436) (lf 13691617436)) (node (lf 106114751766697) (lf 774711504548495400) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820741) (lf 1117018065336205412) (lf 6241820741) (lf 6241820741)) (node (lf 141303419347177) (lf 7305757414586021543962) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269787) (lf 107214464483380) (lf 1269787) (lf 1269787)) (node (lf 12819341499) (lf 139654084034686) (lf 12819341499) (lf 12819341499)) (node (lf 123709890928845) (lf 1112477079225761818) (lf 123709890928845) (lf 123709890928845)) (node (lf 2056315) (lf 990879885126402080) (lf 2056315) (lf 2056315))) (node (node (lf 1297071879269629980) (lf 878307491728326696) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12953575611) (lf 9297996768450533867548) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 1044942877702815812) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881518900173848766) (lf 8191237177614407335996) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1071978764487606352) (lf 1597587)) (node (lf 128655344124066) (lf 1117010368419266646) (lf 128655344124066) (lf 128655344124066)) (node (lf 745483) (lf 900825490133614636) (lf 745483) (lf 745483)) (node (lf 1639378441399517228) (lf 8707745983091911983112) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805715081) (lf 3211625) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 864786795630952494) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 136355549806712) (lf 5839052823) (lf 5839052823)) (node (lf 2023603) (lf 8707755000186771390490) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521691) (lf 138551552508028) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 7895981166252251250712) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913288357382577635406) (lf 1112516662047604768) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 9372081034554964132026) (lf 7231970450385677025328) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454617) (lf 878300894926897196) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737953509409) (lf 9298275991627431346204) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214755541699262988326) (lf 1153030364848906310) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358904033) (lf 1071960072789819452) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 131956831969382) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 9150422825756193669166) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 8191345235418162102280) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966516727954) (lf 3424627) (lf 98966516727954) (lf 98966516727954)) (node (lf 1466519) (lf 123158188392512) (lf 1466519) (lf 1466519)) (node (lf 189124053729304) (lf 806232303356608520) (lf 189124053729304) (lf 189124053729304)) (node (lf 7852564565) (lf 7305703374689027883040) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894365) (lf 878300893853155356) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472891) (lf 1008923974476415000) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 1062947930162167856) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768221) (lf 9445615768031868780592) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10773348927599370584068) (lf 1116999921649516590) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 9445602264933327044768) (lf 9150395800859894513704) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 1112518865231642718) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482761497348356702400) (lf 8191246189211708604484) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 92919001391241) (lf 3260747) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 131951597060120) (lf 1450033) (lf 1450033)) (node (lf 22549241934) (lf 1080980471687053376) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735759) (lf 720660608143589402) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429708439) (lf 3539325) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 123159664787542) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 1112497968739041288) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 9445579730438756728864) (lf 1040503) (lf 1040503))) (node (node (lf 10805829783) (lf 109964250300446) (lf 10805829783) (lf 10805829783)) (node (lf 139100905906333) (lf 8412471988117571960860) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 1062952878165819452) (lf 15504007331) (lf 15504007331)) (node (lf 9445872510601273245884) (lf 8707854091473201627184) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3288670247) (lf 131954483085370) (lf 3288670247) (lf 3288670247)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 7305631303900850290696) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326235) (lf 8707863109667572662340) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 8707908146763358076998) (lf 155655)) (node (lf 12550791341) (lf 136352865214584) (lf 12550791341) (lf 12550791341)) (node (lf 128106595131529) (lf 1117024660258488360) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 846751502105542664) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892837521) (lf 3244383) (lf 13892837521) (lf 13892837521)) (node (lf 132503030833297) (lf 109962438246440) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804051) (lf 1008923978502946900) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837104) (lf 8707709964190497603610) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590957989897477251082) (lf 13423370384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845856923) (lf 6346382606463792283672) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 1112485875721568288) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833451) (lf 1071944679627030560) (lf 8523833451) (lf 8523833451))) (node (node (lf 106113677910169) (lf 123158389915688) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 8486367050803601473564) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 1062957272185798724) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841345) (lf 9445615774628938547260) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 1153049056546455632) (lf 4630585349)) (node (lf 59927477755949) (lf 126458871177318) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 123158725492780) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 8117459179931387346952) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (node (lf 16443220149) (lf 963869285968166964) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 9150621013826612281444) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 999883785980477466) (lf 1859795) (lf 1859795))) (node (node (lf 10805813403) (lf 878300893584719896) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311917) (lf 7822230218754297856024) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195679) (lf 882802288551682096) (lf 123710025195679) (lf 123710025195679)) (node (lf 68727732019261) (lf 8191201142220318539824) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8265006124671624741008) (lf 1026927928967725100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288241696) (lf 963880282023968798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608643271) (lf 122057803939920) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751841) (lf 8781641074365243818044) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 136355548954691) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 1008911881727377460) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 8560289124092278980616) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 116560313417880) (lf 3408249) (lf 116560313417880) (lf 116560313417880)) (node (lf 1368215) (lf 1116998270368809024) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 792708309194244104) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 8560081971703559094304) (lf 16712114405) (lf 16712114405))) (node (node (lf 1810589) (lf 963877533110681628) (lf 1810589) (lf 1810589)) (node (lf 103916399599773) (lf 6198817663272125448220) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474209) (lf 1153019922709741616) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719069) (lf 8560181059691454447664) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6912548903) (lf 954870335466537012) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1008908582387138600) (lf 581699) (lf 581699)) (node (lf 1621353597059760168) (lf 6936669400828223897608) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3547567) (lf 990899676335702084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756688309946753158) (lf 3211601) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737416605737) (lf 864776900026302492) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549241934) (lf 1117015865776078912) (lf 22549241934) (lf 22549241934)) (node (lf 140203773452463) (lf 8707583863400931000346) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214797335) (lf 3441023) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 136354475409528) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 990890333439754248) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 8191237162221244547104) (lf 2089207) (lf 2089207))) (node (node (lf 12819095707) (lf 1116999920575774750) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 900814493943431196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778806341) (lf 1153024867290284083) (lf 6778806341) (lf 6778806341)) (node (lf 69827243663455) (lf 8707863098672456384560) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 7046832169) (lf 109964250579008) (lf 7046832169) (lf 7046832169)) (node (lf 1026937276964839618) (lf 131954818482216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835899561) (lf 8560009900915381501960) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440927) (lf 8781713136357328388164) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 9445804931310846591046) (lf 286739)) (node (lf 15772115117) (lf 1035944475614822484) (lf 15772115117) (lf 15772115117)) (node (lf 127556839325832) (lf 9372080988917983051816) (lf 127556839325832) (lf 127556839325832)) (node (lf 1958123) (lf 8707709954294892953608) (lf 1958123) (lf 1958123))) (node (node (lf 113261375897744) (lf 3375461) (lf 113261375897744) (lf 113261375897744)) (node (lf 132504104607889) (lf 131952670801960) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443482325) (lf 1026943874704900182) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 8117450182627737239578) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 15033565251) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026797) (lf 6346436649659320827928) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 1112496870838009888) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 8781641058972081029152) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 131952670171176) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 1026930676673052700) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611204) (lf 135802974240838) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 14167680482238421467200) (lf 8560181066288524214332) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 2617319431) (lf 3195197) (lf 8707863122861712195676) (lf 2617319431)) (node (lf 15906250925) (lf 136354475827320) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 9150539918246993887276) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 8781541966586139164680) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 1144013271063314484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 1135039062794535012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 1153006175592775706) (lf 2007157) (lf 2007157))) (node (node (lf 12684861595) (lf 1026927927625547800) (lf 12684861595) (lf 12684861595)) (node (lf 68723570745373) (lf 9150395792063801491480) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610245099679) (lf 891811144321777712) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727329366109) (lf 9445579739234849751088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1859747) (lf 131954482970668) (lf 1859747) (lf 1859747)) (node (lf 106115557105825) (lf 8412490009113151242280) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 135805524607056) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956250849) (lf 8781650081564498575420) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972292462395396) (lf 3211591) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879702695) (lf 1135043458626453624) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1008911882130030650) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 8707908112678497615880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 15034024080) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 846751504722788360) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 7231970441589584003104) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454295) (lf 131951864864796) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115557138589) (lf 1008893188418813980) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668512) (lf 891816092325429308) (lf 140752589668512) (lf 140752589668512)) (node (lf 139104664527069) (lf 990888681219424304) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11342766215) (lf 131954483036212) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 9371783751342576058408) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 8117261021547782684680) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227913) (lf 1071964470836330564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812294652559497) (lf 3342673) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1369129474381414440) (lf 131951865495580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 1135039060378615872) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 7305703371390492999706) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805780631) (lf 3309953) (lf 10805780631) (lf 10805780631)) (node (lf 12416524441) (lf 1117018061578109028) (lf 12416524441) (lf 12416524441)) (node (lf 1567303803656110108) (lf 1062924286098300936) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658034793) (lf 9445615759235775758368) (lf 8658034793) (lf 8658034793))) (node (node (lf 8191210140627843104918) (lf 810740295393411083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 7084360458003596869660) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 891820490371940420) (lf 7852630117) (lf 7852630117)) (node (lf 115457138711701987074490430) (lf 8781695110963702595632) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727649128457) (lf 1026927930309902400) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027664488512300269574) (lf 9150539916047970631720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789159081) (lf 6936768480020026228744) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244321) (lf 1044943972181082182) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1071977664975962192) (lf 1204359)) (node (lf 102266259734690) (lf 123159665205334) (lf 102266259734690) (lf 102266259734690)) (node (lf 876623) (lf 9297969755648862617644) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 882780299124572168) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1450129) (lf 3359079) (lf 1450129) (lf 1450129)) (node (lf 417811) (lf 810742500590780460) (lf 417811) (lf 417811)) (node (lf 6376054867) (lf 9150621006130030886998) (lf 6376054867) (lf 6376054867)) (node (lf 2007251) (lf 9445615755937240875034) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 16107307019) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504349) (lf 1008898685708599320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1112497970349654048) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 8707908125872637149216) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863938193) (lf 1116999921246863400) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862583857) (lf 1008923974744850460) (lf 70922862583857) (lf 70922862583857)) (node (lf 57731273252903) (lf 1112518863621029958) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002353) (lf 990895278289190972) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1122439) (lf 3375425) (lf 8707908159957497610334) (lf 1122439)) (node (lf 12685025453) (lf 131956697751652) (lf 12685025453) (lf 12685025453)) (node (lf 1053962173398220994) (lf 131956429127724) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368016167116) (lf 1044909887320621064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990681) (lf 3309935) (lf 12147990681) (lf 12147990681)) (node (lf 1515671) (lf 131953878761530) (lf 1515671) (lf 1515671)) (node (lf 8120885273) (lf 1144052859924365436) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 8707908122574102265882) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730843) (lf 1135014318682636312) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899516968988) (lf 1080969473886257176) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265145767599913156766) (lf 990890336124108848) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658288700) (lf 8191237171017337569328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6778429485) (lf 878307492130979886) (lf 6778429485) (lf 6778429485)) (node (lf 7121298999747529801888) (lf 6862999535715749363752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076843046387410583718) (lf 140754065293392) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700960) (lf 9445795918614033694780) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 84122371432583) (lf 3342663) (lf 84122371432583) (lf 84122371432583)) (node (lf 1564847) (lf 864774701003046936) (lf 1564847) (lf 1564847)) (node (lf 1695943) (lf 9298194943326812946490) (lf 1695943) (lf 1695943)) (node (lf 140203907735787) (lf 6493974574551758274586) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429659287) (lf 3391869) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 136352864796792) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 882780301741817864) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 8191201133424225517600) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550798358) (lf 1135014318951071772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472861) (lf 6862945485923151052828) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181492323) (lf 990895284127760444) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345131196) (lf 1071953475720052784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503581351) (lf 878307492936286266) (lf 15503581351) (lf 15503581351)) (node (lf 1459221260487139394) (lf 1008911880922071080) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404873) (lf 8781343808202534502408) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162395) (lf 8707854102468317904964) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13758734481) (lf 3178845) (lf 13758734481) (lf 13758734481)) (node (lf 132503030849705) (lf 810734804009386014) (lf 132503030849705) (lf 132503030849705)) (node (lf 8043744303020015894674) (lf 16107962568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363565) (lf 8560081968405024210970) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416458905) (lf 107212988088350) (lf 12416458905) (lf 12416458905)) (node (lf 67624059232283) (lf 1117019161089736806) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890978005) (lf 1071955126732570632) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812360888) (lf 8560181050895361425440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35736342749209) (lf 837761894164414504) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 7896044218846057807900) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 107760126132292) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887615) (lf 9445804919216218685488) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128105521160329) (lf 1135014321366990912) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466157489772093634) (lf 131956429094952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052578913616040) (lf 8117360100739585015816) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195173) (lf 8191345269503022563398) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 8560289158177139441734) (lf 155653)) (node (lf 8560118009301034123400) (lf 125357748936804) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 1080990365681238056) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355992209000642732130) (lf 9445525674049088651272) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10671497351) (lf 3342685) (lf 10671497351) (lf 10671497351)) (node (lf 132503030833321) (lf 810740301567524904) (lf 132503030833321) (lf 132503030833321)) (node (lf 7852499029) (lf 1135032463845720164) (lf 7852499029) (lf 7852499029)) (node (lf 132507057856689) (lf 846761397710192666) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 107214867136570) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 1135043455203901560) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 806241100657721370) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 999887084515360800) (lf 8523849851) (lf 8523849851))) (node (node (lf 1297071879269629976) (lf 109964250382376) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953575599) (lf 9371783744745506291740) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644037) (lf 1112516664463523908) (lf 134705812644037) (lf 134705812644037)) (node (lf 9408965512754617893054) (lf 8560172059089269456956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1153043558988234832) (lf 1597603)) (node (lf 1417261) (lf 1135024766928781398) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 1008911881190506540) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788191944845590572) (lf 8781532959386884407304) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11879456905) (lf 3228009) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 864790094165835828) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 138554573062268) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 8781541976481743814682) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 139651064135806) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977645) (lf 1008900884731887640) (lf 35738221977645) (lf 35738221977645)) (node (lf 12913148743045081579550) (lf 1112518861070893088) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2072701) (lf 7305757426680649449520) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454609) (lf 878307491996762156) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 1008898686111252510) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118569510) (lf 1153057307581481030) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358904001) (lf 1153024867290447932) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 61027123601455) (lf 1117019164512288870) (lf 61027123601455) (lf 61027123601455)) (node (lf 1810637) (lf 7084387492795500675124) (lf 1810637) (lf 1810637)) (node (lf 9298240007367613317292) (lf 8560280116893024223240) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116558702772370) (lf 3539315) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564839) (lf 1026926277821235264) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 1112477078017802248) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 792721500716531744) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378013) (lf 878307490923020316) (lf 14832378013) (lf 14832378013)) (node (lf 103916399665325) (lf 1080981568514342936) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 1062946277069520944) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180253) (lf 891809488611885104) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10773348927599370633220) (lf 1135014320159031342) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 9445602263833815416992) (lf 9297969753449839362088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498665) (lf 1112519965682810988) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162371) (lf 8560181070686570725444) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187435657) (lf 3293515) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 711654512695427100) (lf 26941189365801) (lf 26941189365801)) (node (lf 22549241934) (lf 1008923977160769600) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735727) (lf 8117288053041151606810) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 3359103) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 131955757809750) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 98415418146824) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 7305793446681575456800) (lf 974951) (lf 974951))) (node (node (lf 12819112095) (lf 963877533244899358) (lf 12819112095) (lf 12819112095)) (node (lf 7084401006900703232156) (lf 1080956280014962716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8634112179769926238370) (lf 1062952874139287612) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2089087) (lf 8781641067768174051376) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663433) (lf 1116999922454822970) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 123158725460008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789388489) (lf 720650712538939400) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490077) (lf 8781650085962545086532) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286727) (lf 3260721) (lf 8781695123058330501190) (lf 286727)) (node (lf 15772016813) (lf 138551888470140) (lf 15772016813) (lf 15772016813)) (node (lf 127556839325892) (lf 1135039058768003112) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941739) (lf 8117414143935113560072) (lf 1941739) (lf 1941739))) (node (node (lf 95668115996806) (lf 3277151) (lf 95668115996806) (lf 95668115996806)) (node (lf 106114751733905) (lf 123156577779752) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916741) (lf 1080981572540874836) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731804336) (lf 9445579727140221845530) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85232590957988797898440714) (lf 116561319952468) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 7084252369413516525592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 882793492458659872) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833435) (lf 1153009474127659040) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863954585) (lf 1026927928699289640) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 1080969474154692636) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040516) (lf 1112518863486812228) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70927023808577) (lf 891816085681651772) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 565253) (lf 3506491) (lf 1071986461069115472) (lf 565253)) (node (lf 7315365933) (lf 16107962379) (lf 7315365933) (lf 7315365933)) (node (lf 1925325) (lf 1035937877001551916) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 8191246156226359771144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237139) (lf 3195245) (lf 1237139) (lf 1237139)) (node (lf 1098981675520925874) (lf 131953476108340) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553951430) (lf 9298194966416557129828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 1044919782925271066) (lf 1859763) (lf 1859763))) (node (node (lf 10805813403) (lf 878307490654584856) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311901) (lf 7896017195049270280216) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 882803945067020336) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 8560136023695180660784) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8265006124671490523280) (lf 1035935128222482476) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691323553) (lf 131956429013022) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 135804584968272) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224686305) (lf 9445723861019995635772) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 1360147564766552102) (lf 136355549569144) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6376005711) (lf 9298023803242437673012) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 8707863076682223829000) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 1135012668878323776) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 1112485874110955528) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 8707655924293503942688) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 123155771842588) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021037) (lf 6346391615862070296604) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752589668572) (lf 1153057306105086000) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224653533) (lf 8707755012281399296048) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6912598055) (lf 123158390014004) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 1080966176425066536) (lf 680003) (lf 680003)) (node (lf 1621361843598311464) (lf 7231817306008113594376) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3383707) (lf 999906875724660804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900803498022609030) (lf 3244369) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1369121227842879528) (lf 109961632940060) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2752593) (lf 1135030264285593664) (lf 2752593) (lf 2752593)) (node (lf 9372026984762366017742) (lf 8781370839695903424538) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214797321) (lf 3539327) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 138553498665084) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 1112510063367127048) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023655) (lf 8560172043696106668064) (lf 2023655) (lf 2023655))) (node (node (lf 14966579355) (lf 1135014319085289502) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808193998979228) (lf 1008900885000323100) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971973) (lf 1153024870713393212) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457138711704186634747998) (lf 8781650074967428808752) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3825541129) (lf 954870336271843392) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 1117002670025932840) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 8707583853505326350344) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490079) (lf 9445795923012080205892) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 999920069864292432) (lf 548883)) (node (lf 12550791331) (lf 131955624009812) (lf 12550791331) (lf 12550791331)) (node (lf 127556839309448) (lf 6862999537914772619308) (lf 127556839309448) (lf 127556839309448)) (node (lf 1925347) (lf 8781496930589865377800) (lf 1925347) (lf 1925347))) (node (node (lf 113261375897734) (lf 3391845) (lf 113261375897734) (lf 113261375897734)) (node (lf 434227) (lf 1116985076229275688) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 131956429471830) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 8191237158922709663770) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 15033983120) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026781) (lf 900812294651707416) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 891800691847618592) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 8560289137286418513952) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677893785) (lf 131954482937896) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 131954818383900) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 990900781685899334) (lf 1892455) (lf 1892455)) (node (lf 1729453183866994752) (lf 8707755018878469062716) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 8781650099156684619868) (lf 4764803079)) (node (lf 1548461) (lf 138553499082876) (lf 1548461) (lf 1548461)) (node (lf 1794243) (lf 1008923975818592300) (lf 1794243) (lf 1794243)) (node (lf 132507057627309) (lf 9445624753240890982408) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 864793392700719162) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 1117024664419237990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 8560280126788628873242) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345243) (lf 1035935126880305176) (lf 14832345243) (lf 14832345243)) (node (lf 95507501207548606221221916) (lf 9371756720948718764056) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699612319) (lf 1112497971423395888) (lf 140202699612319) (lf 140202699612319)) (node (lf 68726792364093) (lf 7305793455477668479024) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3557138473) (lf 1116999921515298860) (lf 3557138473) (lf 3557138473)) (node (lf 141300197728417) (lf 8486276985408123666472) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 130853897093200) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956250817) (lf 9445732868219250393148) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040468655) (lf 1144050657881211000) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 9298023806540972556346) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 8781695088973470040072) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 125357748519012) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 1112492471180820488) (lf 8255135771) (lf 8255135771)) (node (lf 16980549813) (lf 7305757417884556427296) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121435) (lf 131954482839580) (lf 34636831121435) (lf 34636831121435)) (node (lf 139101174472885) (lf 1080950782456741916) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589652128) (lf 1112497972228702268) (lf 140752589652128) (lf 140752589652128)) (node (lf 139104664527037) (lf 999895880608383024) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 900825489865179176) (lf 1728707) (lf 1728707)) (node (lf 128108608659657) (lf 8191047997842755108872) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260681) (lf 1153029265336959044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 221195) (lf 3211609) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 1116978479159509020) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1144046259633373248) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 792718202181648410) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893321) (lf 13423370251) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 1135032460087623780) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846287716380) (lf 1062947927477813256) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 113643749955258445950943288) (lf 891800692518862880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1318945) (lf 810740296400142376) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1008905283046899740) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 1112497972765573188) (lf 7315693637) (lf 7315693637)) (node (lf 141304358985967) (lf 9445777897618454413360) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 97318121824393) (lf 1035935129564659776) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736546106338197510) (lf 1080981569588084776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835670185) (lf 7231916385199915925512) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277089) (lf 1062958370958999622) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1153042459476590672) (lf 1335431)) (node (lf 128654538801314) (lf 1026938375871692886) (lf 128654538801314) (lf 128654538801314)) (node (lf 647179) (lf 7084387488397454164012) (lf 647179) (lf 647179)) (node (lf 68726792429613) (lf 8117450172732132589576) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805715081) (lf 3408231) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 864785696119324716) (lf 1482931) (lf 1482931)) (node (lf 5839151175) (lf 1117024663345496150) (lf 5839151175) (lf 5839151175)) (node (lf 2007219) (lf 891797393983979546) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 16107307075) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 1080956279746527256) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 98417028759584) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816699) (lf 8781695102167609573408) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454621) (lf 1135014319756378152) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 1144037461124431900) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808365639) (lf 1071965574978715718) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 999902477678149692) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 8781713150650979549278) (lf 10134560903)) (node (lf 130304812916909) (lf 1117018065000661092) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738501) (lf 1117015864433901612) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167084) (lf 1062924286098538504) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474329) (lf 3482023) (lf 14295474329) (lf 14295474329)) (node (lf 2023609) (lf 109964048859200) (lf 2023609) (lf 2023609)) (node (lf 8120868889) (lf 135805524607027) (lf 8120868889) (lf 8120868889)) (node (lf 8389566565) (lf 8781695098869074690074) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319069) (lf 1144021517937393688) (lf 1319069) (lf 1319069)) (node (lf 106115557187765) (lf 9298023787849274884120) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 1112510066051481648) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852565098911132447113276) (lf 8560172052492199690288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773132750418941853700) (lf 109964250431534) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 9445602264933595545776) (lf 7084360464600666636328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266164902) (lf 1062970470351863900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506747171700928) (lf 9445804925813288452156) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 92918464454791) (lf 92918464454791)) (node (lf 1958063) (lf 109961364504600) (lf 1958063) (lf 1958063)) (node (lf 16040845519) (lf 123158725656640) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 6936696432321592819738) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 138551888052348) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 1112496869227397128) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 8560136014899087638560) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613844549654) (lf 1144021518205829148) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103915996946589) (lf 7084306414808068325404) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 1112510066856788028) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345000124) (lf 1153018270220681264) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503515783) (lf 109964250529850) (lf 15503515783) (lf 15503515783)) (node (lf 1459212463387459588) (lf 1080969474959999016) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789404841) (lf 6493974564656153624584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195163) (lf 8781641078763290329156) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11544002704) (lf 3195229) (lf 11544002704) (lf 11544002704)) (node (lf 106114751783057) (lf 963857191340261406) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 139653010751614) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 8707655920994969059354) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393353) (lf 107213659177000) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091634) (lf 1135033559599251558) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218715) (lf 720660606197432346) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 8707755003485306273824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342732825) (lf 878304193193394216) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 1008908581581832220) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425541) (lf 135802840023108) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445881521099734106334) (lf 7305793462074738245692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 828759099802173576) (lf 1144021520621748288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7896134315035445444742) (lf 1117015864165466152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 8191147077034557440008) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 8560280150977884684358) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 8707863110767084290118) (lf 286725)) (node (lf 1044936280432255112) (lf 126457260564582) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 110514274869385) (lf 9298194933431208296488) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239175) (lf 3162463) (lf 11745239175) (lf 11745239175)) (node (lf 106114751766673) (lf 837761899331797032) (lf 106114751766673) (lf 106114751766673)) (node (lf 7852433477) (lf 1117019164847833190) (lf 7852433477) (lf 7852433477)) (node (lf 141303419314353) (lf 8117414153830718210074) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85231410240267290920763402) (lf 105562780467211) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138001394393243) (lf 1144050654458658936) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 1112496870435356698) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615723) (lf 1044923081460154400) (lf 8389615723) (lf 8389615723))) (node (node (lf 1297071879269613592) (lf 954870334661230632) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12953575583) (lf 7896071240443822080028) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 1062957271447273523) (lf 134706081079493) (lf 134706081079493)) (node (lf 2105473) (lf 8707746011679214305340) (lf 2105473) (lf 2105473)))) (node (node (node (lf 106663500726406) (lf 3391803) (lf 1062977062656868432) (lf 106663500726406)) (node (lf 4094042157) (lf 1144031966183538774) (lf 4094042157) (lf 4094042157)) (node (lf 1695949) (lf 1080969475228434476) (lf 1695949) (lf 1695949)) (node (lf 1639378441399468076) (lf 9445615746041636225032) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 11879587985) (lf 3309929) (lf 11879587985) (lf 11879587985)) (node (lf 11363716799950966136882) (lf 109963243552820) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631495) (lf 139654084690046) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 9445624763136495632410) (lf 2056403) (lf 2056403))) (node (node (lf 51131384602653) (lf 878287699444989976) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 9150359763266782461976) (lf 35738221977629) (lf 35738221977629)) (node (lf 12913288357382577569822) (lf 846775148047990832) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 70926889607277) (lf 846773492338098224) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 7084274890716363292816) (lf 109964250415148) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 900818892124225566) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108203214782563297027211302) (lf 120958292295760) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358772929) (lf 8560280145480326545468) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 1360121175547961382) (lf 1135033563021803622) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1941709) (lf 1008908583192444980) (lf 1941709) (lf 1941709)) (node (lf 1957999) (lf 8707854069482969071624) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385106) (lf 3252619) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564823) (lf 1035933477075992640) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 792708304630841352) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 8117360113933724549152) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719763613) (lf 109964250284060) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399665309) (lf 131956428963864) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025212065) (lf 1112518862144634928) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067180221) (lf 8117459201921619902512) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 9371756729744811786280) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 5903651732698609958920) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 8707755023276515573828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3342667) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622125) (lf 756690508969213980) (lf 35737416622125) (lf 35737416622125)) (node (lf 22549241934) (lf 1080981571198697536) (lf 22549241934) (lf 22549241934)) (node (lf 140203773485287) (lf 8191075029336124031002) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 125359359131748) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 74774777298952) (lf 16846119067) (lf 16846119067)) (node (lf 974935) (lf 882793493264105504) (lf 974935) (lf 974935))) (node (node (lf 14966595743) (lf 123158389833758) (lf 14966595743) (lf 14966595743)) (node (lf 9298023808194401697964) (lf 9150341751067296202780) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 1112518862949941308) (lf 1876069) (lf 1876069)) (node (lf 70927023726687) (lf 9445723854422925869104) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 3825606697) (lf 1135014320964337722) (lf 3825606697) (lf 3825606697)) (node (lf 954875284611965122) (lf 1026930677478359080) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132506789388457) (lf 8117288043145546956808) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 8707908145663846449220) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 8781713137456840015942) (lf 548871)) (node (lf 12550774947) (lf 139651400097918) (lf 12550774947) (lf 12550774947)) (node (lf 110514207752328) (lf 9298275998224501112872) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943843) (lf 8191201120230085984264) (lf 16040943843) (lf 16040943843))) (node (node (lf 113260302041222) (lf 3318163) (lf 113260302041222) (lf 113260302041222)) (node (lf 132504104607913) (lf 1026913083681701928) (lf 132504104607913) (lf 132504104607913)) (node (lf 134705007206597) (lf 131956429455444) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011597586608) (lf 7305793443383040573466) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 85232590957989897410068490) (lf 117660831580246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 900805697581842456) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 882803943993278496) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 8560280130087163756576) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910161) (lf 1035935127954047016) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325179) (lf 9150449837458353291292) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004484) (lf 1112519962998456388) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 70926889590849) (lf 8117459208518689669180) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1153051255569743952) (lf 1105927)) (node (lf 12685025453) (lf 16107962435) (lf 12685025453) (lf 12685025453)) (node (lf 1695939) (lf 131954818514988) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 8560181037701221892104) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3244397) (lf 1269907) (lf 1269907)) (node (lf 516153) (lf 1116991673299042356) (lf 516153) (lf 516153)) (node (lf 1108007568553951382) (lf 9371981942711529554020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 1062934181703188506) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 109964250251288) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810925) (lf 1008905282778464280) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162911) (lf 882802291974373424) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492541) (lf 8707709976285125509168) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1335331) (lf 131952938418187) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 7084324435803647606824) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 127555362160720) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686273) (lf 8560289152679581302844) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450159) (lf 138554572824700) (lf 1450159) (lf 1450159)) (node (lf 7449747535) (lf 954873084245606452) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 8781650052977196253192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080579607) (lf 3449251) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1144019868133081152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087635) (lf 846751500763291656) (lf 6376087635) (lf 6376087635)) (node (lf 16712114357) (lf 8781442900588476366880) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832607389) (lf 123158389817372) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021021) (lf 6862900449926877265948) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958095008) (lf 882808893070671932) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224653501) (lf 8781541988576371720240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11342766243) (lf 1026927929504596020) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 9150422822457658785832) (lf 811075) (lf 811075)) (node (lf 1621361843598295080) (lf 7305604282303086018568) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3178761) (lf 1044942872669454404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812294115631238) (lf 3260753) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1369129474381430828) (lf 123155772473372) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1080990367291850816) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 6936768489915630878746) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825475609) (lf 3211649) (lf 3825475609) (lf 3825475609)) (node (lf 12953526425) (lf 139653010292862) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 1112511162878771208) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023639) (lf 8707745996286051516448) (lf 2023639) (lf 2023639))) (node (node (lf 14966579351) (lf 1144021518340046878) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 1080958479038251036) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1153024867290767420) (lf 7315726437) (lf 7315726437)) (node (lf 115457138711704186634747966) (lf 9445732861622180626480) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7046766601) (lf 963877535526600768) (lf 7046766601) (lf 7046766601)) (node (lf 56630687948871) (lf 7896161319033439420456) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 8781370829800298774536) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178785) (lf 990900775847329862) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 1044956066809086032) (lf 548899)) (node (lf 15772016803) (lf 1117009268907638868) (lf 15772016803) (lf 15772016803)) (node (lf 647235) (lf 7084360466799689891884) (lf 647235) (lf 647235)) (node (lf 2056427) (lf 9445579717244617195528) (lf 2056427) (lf 2056427))) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (node (lf 483379) (lf 1134999474738790440) (lf 483379) (lf 483379)) (node (lf 1098999269653364932) (lf 1117015867252473942) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056437) (lf 8560172040397571784730) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759250) (lf 125357412974692) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 7822176175558769311768) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 891811143248035872) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 8707863089876363362336) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863938201) (lf 1116985074618007563) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 1117002669220626460) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 1112510067527876678) (lf 57731273482311) (lf 57731273482311)) (node (lf 1729453183732744256) (lf 8781541995173441486908) (lf 1729453183732744256) (lf 1729453183732744256)))) (node (node (node (lf 4764917767) (lf 3326269) (lf 8707908158857985982556) (lf 4764917767)) (node (lf 15906349229) (lf 139653010710654) (lf 15906349229) (lf 15906349229)) (node (lf 1925315) (lf 9150548925446248644652) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 990866690986868744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537345171) (lf 3260783) (lf 10537345171) (lf 10537345171)) (node (lf 1564857) (lf 109963646206010) (lf 1564857) (lf 1564857)) (node (lf 8120885333) (lf 1135043461646352504) (lf 8120885333) (lf 8120885333)) (node (lf 8121131109) (lf 8707854079378573721626) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684861595) (lf 131954482806808) (lf 12684861595) (lf 12684861595)) (node (lf 95509714830349899919687724) (lf 7084387477402337886232) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699579551) (lf 98418102501424) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419804) (lf 882802289357127728) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6778363945) (lf 1135014320024813612) (lf 6778363945) (lf 6778363945)) (node (lf 141300197695665) (lf 1080958479843557416) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 135805658841168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956119745) (lf 8781695117560772362300) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052934) (lf 3260743) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433767) (lf 1144052856904466556) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 1135030263882940474) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 8781713103371979554824) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 126457260146790) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 882780298319126536) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 846764696245076000) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 1116999920441557020) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557073053) (lf 6346436651858344083484) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 103366106153020) (lf 6913040483) (lf 6913040483)) (node (lf 139104127525053) (lf 1044931877553176624) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745419427) (lf 1135014320561684532) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 7822284270745919422504) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 8559982879317617229832) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293449) (lf 8191345268403510935620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11611119761) (lf 3227993) (lf 11611119761) (lf 11611119761)) (node (lf 132503030849709) (lf 1134992877669023772) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 123159665246294) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 8117360110635189665818) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929289) (lf 107212585435160) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 1144039659342381156) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 1062924286836965384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956185273) (lf 8117459193125526880288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022470681) (lf 878300894658461736) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 7084387479601361141788) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 107757508788275) (lf 7852564549) (lf 7852564549)) (node (lf 141304358985919) (lf 8781713125362212110384) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128104447402121) (lf 131954483134528) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504384708614) (lf 9150548923247225389096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063144) (lf 7305703361494888349704) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293473) (lf 1071965570347958342) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1044957166320730192) (lf 1597575)) (node (lf 128655344124076) (lf 1035945575126450262) (lf 128655344124076) (lf 128655344124076)) (node (lf 876611) (lf 1008908582655574060) (lf 876611) (lf 876611)) (node (lf 1639378441399517284) (lf 8191237149027105013768) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11879456905) (lf 3424615) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 1026915282704957484) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 131956697989220) (lf 6376054855) (lf 6376054855)) (node (lf 2056439) (lf 8117459189826991996954) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 16107724944) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 9150341748868272947224) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 87968916832288) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846250171) (lf 8781713116566119088160) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677861009) (lf 1144021519011135528) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862567473) (lf 8486529180390187106332) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808136231) (lf 1112519963132674118) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969585) (lf 1044938474622943292) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 9445795942803289505896) (lf 11208302727)) (node (lf 15906250925) (lf 1135032463510175844) (lf 15906250925) (lf 15906250925)) (node (lf 15906480325) (lf 1080989266438029356) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 1071931485487497224) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670937) (lf 3359091) (lf 14295670937) (lf 14295670937)) (node (lf 1564851) (lf 954868683783176256) (lf 1564851) (lf 1564851)) (node (lf 189121772027928) (lf 806229004821676040) (lf 189121772027928) (lf 189121772027928)) (node (lf 8389566549) (lf 6936768493214165762080) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894365) (lf 756690501989793803) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187757) (lf 123158725328920) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161129118) (lf 999897535378866224) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792886373586534460) (lf 8707746005082144538672) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10773348927599370633250) (lf 123158389964846) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 9445602264933595545760) (lf 1008905283852206120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870067985174806694) (lf 1112518865097424988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171569856) (lf 891820483728162884) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110510650499207) (lf 3195211) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 123155504037912) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 131954818678848) (lf 1827023) (lf 1827023)) (node (lf 140203907735783) (lf 7231844337501482516506) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 123159530569812) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 891811141637423112) (lf 14967070931) (lf 14967070931)) (node (lf 2023543) (lf 8707709967489032486944) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 878294296917508126) (lf 10805829787) (lf 10805829787)) (node (lf 139100905971885) (lf 900812294920142876) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 999902483382517820) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513899808129212) (lf 8191345257408394657840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486285992611741450374) (lf 954870335869190202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259480481796) (lf 9150449844055423057960) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 6936696422425988169736) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244315) (lf 9445723865418042146884) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13691486352) (lf 3244381) (lf 13691486352) (lf 13691486352)) (node (lf 132504104607919) (lf 123155906691102) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820755) (lf 1035953272043389028) (lf 6241820755) (lf 6241820755)) (node (lf 141303419363561) (lf 9445525683944693301274) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715631349897) (lf 94567664214060) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 136355549151352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 806232304564568090) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 8781541979780278698016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625612834976808796184) (lf 864783491727163403) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 8412553052910864777244) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 1112510067393658948) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099734106302) (lf 882808886426894396) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1044936280432255142) (lf 116561655914580) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486430125394151096454) (lf 1135030262674980904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 8560081958509419560968) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 8707854103567829532742) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c09191591d05367629f853d09be0264047889f808612c20d4ce35089e1134224889f03524024584c09915fb0974049489f889e11348b585472296098c224841b202640446d1875f0c46026445680931602235c121868f0cc2199440485c115fa2c24137826d039616941bb8773113e233c47541a9889e38d422485490132023c0498045008609746cf8d9d077204f40d44e35889e45ac2a3844d0892106c20c916722aa45a47188e350c4645fc7155155889a45548ae9146a2ab45bc8b5841b22be45528bfc12722fb22c48bdd08309e945be8a4839d089e45ac2a384490836111426b916f2026404431188ad11ae2024137824322f3025400f91778c2610ea8b7c449073a106c8b78779201e45d63119173915a235c404917183d209ca8a4d15d229138d67168e331c6a45b626b877922d945be26b916d8a8a14fa8b5c22704523e528b4cde322cf00ec04b808ea2cb049c27a5163815e1d8a8b0c03b013a023a2a3c41b0a8e457e311915d915a44ee46b913a8a8f151c8a59155a2aa3ffa2a3cf95073e11242a3844d200e1e1c13183c122aa2b0c4f88c251ffe01ec26b9144a2b70be48a7c6130445151e7ca844d200e1e1c13191551ffe151c1e0914f1df945567ca844d200e455408f81251d464566057915789c604628aac41909ea220445c886f08d9454e41c887308d9453e1cf914f0a16454661480771599453e222844900fe025c71880ed08da21c4439888f1072203c3fc826f030e090c09080951d46006c3b1514d9f321de47cb51478836401c8a38f90a297111404c90aca293106c77e8ed5228f08ac31151458a7e31a48a1d10f0d1545060f4913f88da09cc89ed11d10e144ee435846ca2731bbc3758542a26f10b412b81b1043944d616086ad0b7144ce12a8090a26303141a980c6a25f15bc7fe512d8ef214fa895c1e904d944a631191279166220a1dcc3b107720b3a892c42922470a8c1508026a24316b420283fea23f0974048511d911e203a88dc873110a4466232841909e5445e2238082a22b10f424883e6a0fb110c83e511382c60594167511183961682459c88f1165150622080828a7b1504218853ca21f198c32d843aa21b037c25750c78dd60e3c86347818dd61e021a6c34d0e2e1d6a433c8670849442e876886aa2130bac061510787120ef284cc6e9213144160299103918e1f4a380c6e905e217bc38050dd8dd21c02472d0dd11c9440646b88aca0d31ba483450cba1960a9a87fc2f720d143d62f890f4a1fb0e243d283c285ff0a5c08282fea1f70a5c17f50f9907643de47388e4a1eb1ba417a86faa1e70b1c1e150f1833a0f02877c199078143b646b8846a1d742a41ef50998bea4262874c4730961439e44388d510d120564678814904b239c41248138bba07560ea85ba8f931f2440982a6a1cb15ec35850c9a1920a9a861c6e905ea430a871c6e90bd61bea870c6e921851fae14b837b020a1b8417180cf0fd5427e1c9867090330bb41c4828f07791fae0ad82b3213e1faa3e5c7cb10310a9e14a82a6a1bf1bac388877ca1bb239c46450db907e233646788cca1b3179434750d78e221d6a864d0c911954356145868ea1a7235c3f850d18daa1d72420c7cb1081228645e88a0a19f1ba436590cd05721bea45fc6e90d9e0bac37d47cd8f9a22fc34950cd8aba16ea865c83d2193237440950c78e3a1e0240dc7cd10360aca862c83b1137239c44d50c38d921bea1d3c83b074d430614f86eb0e3a1ac2156c29d055942fe79f872d1e7142f61bc90bb8e120bf614b82fca1731c443bf476389ba04623afc7630d2e1d7a85bcb5d177a0c6c5e450b585be0b645de50b38dde036c23984aea1631ba43658b4899731b443b08bd98d4a162a5ebc6d30ec12d0e3748b428b271bb40ec85630b7116365ef8bd9096e2f5a1e2c58d0d32164a1e0c3c5056e0f0265bcc71196e1e2c65c50af815e0462856c14500fd42ae36b8588914f04f403f43b7817a01fa1d7c3b7075e0b3a3e3c7c7114d421e8429087215322bc853c8c71091429616283bca14711140a5807ea1430bc43804875908e235c43a424b84960acc402c805213f233c40f43ff87a60ffa84ec6e92131426e2208080a1330bd4380509785da0bcc0d55095915a235c45150938d2e1a9c24b4807917a201a848c2f3040f036c080420184020ae41034b4985ea1bfa5a0cb411691423e17b870096870bdc37f4b41968612dc5a0508d83b615742dc508b8d961be2829c08f012201bc03680e307220bcc829508984a219c2843c3c90ada00ac1ef50858ada1882841c8b9110142061e48575005a0f7a83fc02903de014a83ec60d087541ee303843aa0f306cc3585077847218fa83ac02d07920f7c0e19073909a1ffe44787fea0e3138c21d506f805a41b60f4906b806a014a834c6c90df9419e01681eb0ae20702832c2f303fd418e17783c2a0c32374460485191aa214282fc7fb11ae1f42616c5991859415e1ca871120ad03de07b82cea0bb23543ed505b918e1ff282cc56f0c41415e37585310f3a1e0205bc0b7004d415622e8674a0a71bb40ea82cea0a30e3c38e830ca09f118404a504d88820fa2825c2ef033e0402824c6eb0cd6411e0ed85be996b32d42e28c0aa08b07542dc504381b612ba64dc6e50dce326a621c37106e6310a820c2d306220ea22d0c5570b41) (ReplayFast.packedGroup 6 0xf4420d8419115a21f431084f30ace11f41f551ed823e048c741915d82da4562842c41b22ba421262fc8ad11ae21aa3e0c7c10f760bc41dd817104c214fc21c86729587090c137484783563e342268f91089e3e5c8b58f9503521c9413184490836135c222914b1daa2b0c2a28f9907820e9462f884707a210ec887865d2306382423680ed10d621b443988d7118e20e445688770ff218840c2856702a20fac2a1847d093212fa423c4451f1a11347c884d70892105c7be846d10d621c446b888f108e203c137824323063824207802b157a308c1ee807723c711f428b4c5f888a309c564809700ee145c62f8491081d2b0e76a844509ae098c28a91d71f320f041d28c2500ee2b0a8ebd16d02de47728eac1f323530e7407691a584e6202c46387d300b301640008056a343412c177919f858e0eea8ccc273230f1f4c463880aa1d742142b690ea9d430f44750850ea2df123c24491daa02312447fdc3d107d53a86247848923bd3a7e594831d166d368687687f09b330f5c30a843a94d7185c30a86b0835706a439281ab1fea475411587350e5e3fe46cc914b238611143928ef5073a3a7c0a88da10272137428a8a6b233203b48c3818494d7469453987b914d536860a88ef5073a11248d0825d230636847144e9f9d3e040c09c919e9d3f11247f891671c523bd41ce91a11d3a055c6d0d18723a536667fc85451b2f111426b91d89b2b007410d41ab83521124227844d1b423a8474f91d70e4a02640b38093011e01140218d950e6a366c6cc900f035640426cac1671b2a365c800900303570ee413085490ef21efc0d582f7059d3a867fd8735200d3a7e0d48da123ae113c8b584491d4205440b68e9f1dfa3ffc8079011073a049c3bc825d23a6460c3fb8e31111e203c8b74e9f8e6a3bdc8f18e9e9d4306a46d091d7089e45ac22491671d423bf480790111c620e743bc91a9201619fc22491eb84ba45528d4c1f3227d45e689e846c9d431cd477b8e2b073a3a8474f84e322f2047c8574ea1a3523bda6d0d14b089a368477c839d1d4205448a9818501da38b48f4c0972145479e01d809700dd478e09091d322a7454c3fc4ea1889a3be48f18ea123cb04e48b151e3889a11248b38e2d23530e74090917981da11b40c3901390e63a9e41c87f89b43113c8b581a90e4a45e40a8816d02de3684397839f1dfa3a8c09091d30fee223c40782732146025c8d44da189ae11141318449202647741e08f011b423694753839d024247860a58517128a124c24591dfa3b610ea8eec4d70a8a1de4287853921d31bbc87451db8c22183c358517983521c9422791db0e5e403c26b9178a3b7135c8ed9179888a112412e9178a3b7113c809c4d7088a404c2a291d982961452896c1672259475e39787311ffd47567fa87351fdd474e1ce8182a3a3124428c51cf8446007404a51cd85f2088a8e5d0510445472617283baa38f007411151c58486054404a51c3a3823fdc22a8ff0a383113c2269008a37f15d431051bd89ae45b486b853ea3771384308843aa373111485651b781d203128dac1b3044544b62a4912ca3671a643528760a3631de433951af87ae1ac28d6c4d722ed46ae01080c2a35307a471851a781da061a8d2cef5024e46928cbc12d232e01fa419c8d71065468e5e883111789464e4fd843a9b3b0bbc1dd41a99b3a06a47c64d9d9b3a06a422491930132468c0af8e9d024a46968518feea347047c04c914b011e3fbc00d812500fe3a748cbc42b0231457e46a87db22be042a8c9c1a91b3a452c8c9841b08323fd47f7917da2fa188a8b9c0f900d9367e00e914e9b3b06a47c681a92326367477a839d024e048408f841b1fea46847f7919f0c4602bc26e8151115a22c408d88d711720be43f888351b3d36760d4919722e605441ce919308363fd46ce8622a3433bd40908e9ca33f3a748b18feea33b15bc0e0519b88fa13da8ccc0971c5145ce0d49193232e0e748b9519384563fd28b9c1a922e611248b38e28a2e7106c8b99192a32f06a477a519582da458a8c9c6231fe9464601583dca28f11f406280e900a1367e19b8185054a03a406141a983520544226844f1b3e059c0af90091f22451c75088ab11aa1f6c224841d083202648af810b024a428c7fd515f85f209743098223003a02426cfd16b1b3e3e5420d915ea31f0e940c151898ef246228c6c41909e9462626b8445029615142888e350a71367e8b5844d0892367c77c9147073a22b446b880904de090c8c48e2d230700ec8c151899b3e113477c9147073a45ac8b951498cfe1dd43394d9f835205448b5841b02da367c8a491890242457c751518b91721fd28c4c39d0306461e3fb888f101e45c26cfd16b035205440b68d9f230e0e748c581212311462e224841b1d46373c311803b012e22b404888d70486202413751898892106c8c48623230a38c28c4c39d1b39461e8b581a902a205b46cf84491bc6461601d825d2307025c048518191ae21f28bfc1e900a545be1378273048607cc80591698cfe455630986729d4b0e748b84e35891612c26d1c6130446009421d4d9f889e106c8078eff1d4a188c1ce81211b3b22b446b87f10305151e09284f48353113c8b58547089a112420d81a91f223e647ca8f971aaa4534311916d11623e3c45c88811b3e3b542a48d9c9b3f11347c8841909ea)) (q (ReplayFast.packedGroup 6 0x5b43bd8121024e3aa23bdc66702da0544115844b08361dec5c58623115622b445888d511ae22e43ed8809106a02ae1ce844b089209bc1398243230607a467380ab1ba12e2e1ce8449083a10643978735203a3aa43bc8b8b0fdf042c3ed88d50fde060a5c5cda90ffb0be412e86130ff91dee1ce822b08a6112c20e841b0832406c75887350c4622ac45688b111aa235c45c87db0fe220d44408109067613dc05482a508fa031c074817e8ccf112c3bd8666970f1cd48be47fd8cee19cc111867f036606c42dd477b823e048409391591d51199e224839d0456114c225841b0ef6199c31188b1117220d45c34667889611248b3822b0e6a199c71b477b8892459c1ce822b0836406c71f873522e9196611583370352114c2258449083a106c20c8f031e161cd431188ab115e22c446a88c711721f6c3fe88810cb205440b68e63024a042c08484f705f202a4009800508fa0974309821f0446460c00e8de5012207a403b81bd054a032232cc1a908960cdc781877b0cb12e1e19c87ed85f21e4e12e8613239d1dee08f812522b2398a32cc1a908960cdc8c68f02869b22443f64337869a1dec2a982630ef60f040d4834d08961e4c1ce83370cb2047c09091951d5d1966225865923d238f232cc0350a0303b40c387f511721f540f4805687df12ec5c34337845606a41a6877b04c60f043c9839d0896106c1f78121066e05440b68eb321461cbc04b86231ba222b407688d70fe2061219bc121023e08ac1ce84d70352114c2258449083644e428086590e5e188c45688b111ae22e440488ef106a1e543b28543088a309c1528849066d19668b18eb28a03458c75843ef83520d343bd826307821e4c1ce84d7088a114c22584490a02347c297814b128a2e345c3843b07de19645c54d1f873a135c13183c1088a44e40a58945171a10ec8a1865d0c22150c04a804309621a6c239875b0a2d1e4e26b844508a6112c224841d083610647848f0d1e1608ac397839f0c4622ac45688b111aa235c45c87db101223bc41a87950eca1e4c19c8337023e0a9468f815102da398c08780a90192184c28291929a3f0a9408f8d2109ae150c613c26f0486025400d80431c6a03223c9c4d70f251dee0d4834d08a2112c2a290211e0a08ac85180970ef52b0e22291e08ef738e4333c1e923511406818868b0e5e2e342858c72869b06a43bd844504c60f04228844b0892106c333902520423c14397839f0456188c45588ad1162235446b88b90fb6202441a91cb02a2140408f812122d63aac26e80af0a22020c08d86d30699140622884530896408c224841d08320ce419d82a50f26137475581090152052c064850117211e4e17c844523a1199e13183c10896199c784839d044e112c229902d09ae1114224841d08321e4c0a8816d1d5e048489d8725109220c619c810b20ba20c2424c2f923a11e4e29f8d1f0cca19a44fb843a8ccf135c22282630782112c224841b082e08ac333839d0f26188c45688af11ae231c4048849158605b4613811f02421444851847d0922025c74891911ba1309e1ce844504c61124613868b02962e444a2851108761b4c308875a984f309c5644ac384c62b0c68fc095003e4512613d14d184d1e4e222872523b1199e11584d704c60f04229844b0892106c7868f0b0e5e0e7c31188ab115a22bc45888d511ae231c45c87db101223bc42488350cce05440b68e630896347c2228449082e09cc13782430156460c08f8de50a2211f424891911dcd199e26b844522ce14fc6f287650f261bc426b853f04e609bc0f081f304863c1c04a801f0876443c3338c730bee1b448de40ab8392114c20e841906720cec14b82d506f20424055824c900b0f4420591148ef706a42298451089611243bd8db1204240b426b916d02e205b422291d70e860c348e8424d85662014126477b8352365c222841b0456188c45688d710121fc4228844b08923a846d58dad1e0a1dec3a5874323aa047c0908eab09ba144424591ef9b321ac28eac39d0892472c0a8826f02fe090c8c180ed1c71472e1ce916722e238e2750c41b0456188c45688d71012114c225844909ae3a848e5877922da14e40b786ef2311474612e8da2a3970e74224826f04e6090c8c181e91c7d453603b8b8c9d43114c22584491a423c2c8b6816f2311365e39281a91b2e1dee2258451088a1dec7e6814b23a11dee22584511e0a3a84222916b073a114c811822b04c6112420d913b0872137412e91831c72421c0a5901f0cfe19cc3bd817305760eec5c64ea1889611442228dad1b56114c811822b0892459c71c914d1f9a3a8421c84dd04ba025400e91cb0cfe475480f51ed8ace18828e5cdab239619ca8a6c451089611248b38e3908a6408c115841b229a421c33f901ea2d7047c090851509ba3aaa8a6c451089611246d58453204644ec21c84dd04ba0254339801d239544ee22291d8a25b22e43ea484781da01623e0c157035703b40c041a983563e540d48f8d089a45ac7c888471f1e1cb47cc87c10a923b548f6912d1efa110489d512d8832120c236908589e6227e8c0886a8f8306ac7c6844f089a3e447ca81a9108e3e3c396914d1f323e5c8b58d550e4a11243e0809902ce44b4047853d09be227a3e0cf8f089a3e442278f9704c6112476a87c10cfe3e4c8428f7d088247b489dd13b07d7) (ReplayFast.packedGroup 6 0x1ba437f46fb8dd21bea37cc6e90df10f9e1e883e68f071bac3c146fd8dd21bf22ddc6ed0b75411e37690468b7f1bb42df45b78dda16da822c6ed208916e637685b88b7b1bb42de440187a610021fec3d307f915961eb856487cb0f441f243e987a20fa2821c6ef208512b637784ac896b1bbc25a44af8dde12ba259c6ef0965097e230825ea26b1a8c89a50b18bd642c264dc6e1193541361e8904c916f195429388b7111b22e4446420f8042083c08d51a9a1da1f428cac459087544ee26d913aa32715840135191884e10c4288425384a60b3a45dc88f117546362be85850d6146261e8841307d145f63b38654a22b0f4488a513388c244ca0d6c14101f206b28bac717044100fe01e803ea22b104c88a516d814646e201fc03f059d45ae39285670c4d42a61ef90a90c4145a625c8050a15b0f4488a47d990721f623b1c43d215904be0978762a2c71c4c8afc6d10eb5456630982510439454639a84f4a29b00d419d506185661a4c830881c84bf011412f8090a28b1b443b0514385de030a0b4c169059d44ee26c86b0a25b470c22884532045434e8938624a10f07ec1674659859e07ec32c48238566210c41147dd91ae1f7282ac0590feb44b43fa5051a0a204940938e62a0a33c0c0908ea89d430bb41dd4e358c2a46d26cbc4f51abb061c43ed0d310f92bf6271816d15f9356e0f980589a3f356c6ae82ce99cf0f5421d4c279f021cb47c54b8b84462e1e14f90509103220445c884a95fb046400d808e95871c6c3c048ef8e6a188a460c20d087522b612d82ce90b700ec03548498dde010c259430d853e0e341864837870e0eec15d8172906b0974827483182da42ba407c41b08322e1a3fec39d15911fe63988c6c8fdf1a9430885bb0ced1fb640482728fb70a7c186466784ba184c10e44b18dde12c220ec2a5018d0fde1ce826e867703b402841a98c2e1ac202bc1a908960cec224805708a23e740b3845316123e8a1f5c24322550cee02b81a908a2112c19d83eb02ce057c755914b024a40521f5c4490352112c02b80992296114c19d808f0036465c57e901b024a3ac219dc057013206a422984510896112420e841b08320cec0a8816702be408c8108eab2296089c80a87350c46457c455433b80ae02640d4845308961124049825d2296106c20c902d203608ac5c343398c26087a055c4730d61015e0d4844b01563e8411481a9089602ac76b84531f463e842288f9d1ab2112420d805706763e6c19c87250c4622b446b87f1101223bc1f5815102de428c8c480971f4a382c1d280ed03090fae392844509ae3b5c7d18d5922da3e941d2826f048602543ca801f00861d9421d85430c2212c434d875a8677047c091915d1d090ce608f844b1dae114c7d184511f3a35646ab82630892135c222851723ae3e941e083a521461244249848b012e103c8ed89eb0875015e0d4844b0156114c7d18fa108a23e74224841b067205c40b7866707d6015c31188ad11ae20248b883f680af112c7cd84531f4611241fb844b1f421cb47d28ed708a63e8c2288f9d089200d419d87d300ad0fae2258f9b1f42106c20c917d08a6112c7d18ed71f363e8422483eb07ed196607e806a87d71c94229844b1f4611447ce83a51f4a0e5c6ac8d57006a19641f580579f3e03b402b43eb8ef219fc82a87bd0b5e1bdc1674057883607cc84380571efe1f4422088d707d5196607686588ccf02ac0d4844b08a23e7419c816d1d0a05442298fa31f42112420e841b0832135c22286670e4a188c45588d50fb621240854667888a06a4228844b01563e7426b833902de3b5c2298fa31ab2355c131844923ba3e941e083a515850fde8c28e0a867306a422580ab1f420ce41fb8f9a8cb3090c0f4826d230e015a1fbc41b083245f4225872d1f4a114c2258fa308a23e743bc844922ce382c6ac82630676024c04a801d008a184c10e86730cee01dc33f82011f3e43340f4856f16c50cee225845304ba3e8a19cc44b0892459c7058ed708a63e8c7d084511f3a35646ab82630836135c8b68fa507820e9407681870fe2235c45686230e4a2b0a19bc8c10d2502ae0d4845308a2112c224841b08320cdc1fb9015204640847828735024e08ac1ce8623115622b445888d511ae22e43ed8809106a220419d833909ee0a9423e87ed02a21dec05543f7866e06a4229844b04c6112432c8db3203240b47848127073a089c1fb815102da3abc33387f905f20974309821f0446460c00e81b31c7a02440f4807700f6474429a87ef0cee19cc1e0881316b91fe620e84191061199e0d4844b0cb20cdc1fb816d1d5e0544229902d1e120e7480c812708921cc481787790cce1fbe6d987fc8ccf112c784841d08321fba1fbc44b044e3c241ce9019024e098c22491671c7a199c27183f707821d7c8178731082f45445c843f7806a0e742258453205a112420b87790a861264076818723521fdc3fc81f3111e20e4813880f10b619fc13783f70486165482a46678892112c229902d0fda3c241ce81270832199c19c88371072221427a47d38ef245a2333c4490896114c81687ed1e120e740938731205e112c229902d0ef23abc22491671c7a09743e981f30ccd1f4e20e841904e6202440588d7118e1f743e9810d000a41aa333d169204d196619b81a90cce19623bdc131015e0322333c6670896))) (q (q (ReplayFast.packedGroup 6 0x477622891dc8953031493b80c8894f12a423d41c38162129c23d40a98152004c06482a5038546de05491b6a51b02a4084528b905e1a4a944c15709a60422943c59308054a160218045059d4446229911082d305ac0b45283a3b641c2940c6730ba219da93fc5ff0c4149f622187530926145a93dc1ef20d549e62038491018a032406b927785d2040290dc5672435237622c88dca4e3111c938527584721502939c099114d0286050813d088e020c11c80a0a4e308e4041526f83661592924c6cf249149b621f858307d1497e24f925ea4d70bb40ff526981861b6c062526782ce117c8b05265813a498e01d911f88c2447a930c4030b2a172a92fc4530b320fc2304c60b0c121ac2927c443249d49761cb8272a4b71c942785259815e493212dc25b0129495e89d86b10c1610ea92ac5832021494e12e8222a4a30f4421f843aa49f18fc321874d0d194936273830b0235492e119863ea083181c22c86792081492617586fca48f02c423d5245837a0a9406552438c1a08cc10e51c3a3860f72920c43f0afe161c1f1913b0a2e18ac21d523f89ca1ac291ec4430c7648ee3a98ce78e8a44ec67386b0a473111c05192378472020291ac46122cd20e61e883e907ce10ec2bf858708ea138435846058e0e20e430251fb82a247ea919c4430e9a18ea3c2c38f0e3a1e12872c58121c948c62ae85b88223087c04a8111243948be121826ca45b023c02182cea45711cc25752298c0e19e431f52278152043207fc4cd021903de07f80f6a44b131c27952238ae20f7a910c38b0fb522362928857911a215a83cc11109ca139c83c8220a43f10fc2c386430da63fea8ecc6d30eb90f8642887ce814302641f084490141224631088af214e0f7a050c0a123b2059c7d18f9d04ba114404880471f19028605083e08fdf101c020806c8143028446d80571e4d0f867d0889102be026409e91eb1efe0f842fe85ff1f46485c230825f04ba3c9c8c180911c1600740238223061a2e1c34b86a50fde22d433b857503d2164440985db17cd0f868a58f9b1f42026409e91eb1efe0f2444881671f3a057c74284d300ea217c853802d0aea0f828e3c5fd0bfe3e8c230825d087602448e3921d8e420c3290dc7250c4948663968626a42f029c8f848919612224290ac0a3114d484e2d683fa9613118458452118382416c4578620a41f159c2b7904d080a3e7a906c56707c60714152877aa41715bc2e551cd89c212ba838c45d20e1466e3fd91812335441690591cd02191f7e88287dea41700a400c87cf00a5482636b858aa40f159c23e8ffaa33707042b3861b23363fea902c72d0c45480e1f3806d240342cc1fe51cd835e47328bfc02922fd47fe06291fd8db247de17482aca3bb127c3e7885107e546fe213807e9123026446d8f8d07963e847d185ff23ba04f48f58f7f1122000c8fb48919f423e8c2ff914b1f36026446d8f8d0796477409e91eb1efe46fc26684c71d0a22447ce51fb848602328eec09923b947e61e491f78aea42a28fac87b09e547ce05391e0a37f207c45591be807f00fc03551f1846201f28f5c44100fd4786118909aa3bb089409e807ca3b311540b38f9c87c3120c1f051d78756209c41e51d588b6011c1218094a3a3120c1ee51cf899a042a8e5c48d0d6123b641788eca38711f406251c1835e07028dec623236b108427a51498d96174c2ae858a87f316541fc512d8082101c0374015a0ba133400a8108a2434174266810d002b005440f51118b320fd2808c43d2021443620290aca0a71164820c5ad0ce103ce07980fb059d2bf622c83fc91e7116c023911e91e3116c02380948b5f16bc0ef48e7893e0fca46ec5ad07fd07e6023884283eb07d40fc82ce91b7116c023808e91af10842ff810d1f460be43c9c4610f25028622480a10126023c12a80471f46114c7c648d58076414a3f7c69f0fdd233e22584668fd705dc3f548c78c224522462c6e52221168637285a08b471b942d145a58dca16922d3c6e50b4d0f761e483dc87c30f241f043db87920f6a1efc3c907bd0c0614b83008deb1b8437a47718dc61dc23b9c6e30ee51db6371876c8edf1b8c3b743f987960fe2087c075021d041e03a8106821b01d4086410b80ea042a1f8c3cb07e10fd61e583f49187170c644410980ea04221f9c3cb07e522f61b890409173218489648b588c247aa448c45f15f9218622591c090871164890482f908620ba3f3c8430fcd20e64678860903b233c40e4801907220023f1c8390fc5217646b885c8ff7235c3fd47e591221f9244bc8bd112d0cde46e83369153237446d489591ba2252413c8dd104d1fa647387e8911f223c47948a5917223c243cc8b910f1221e46388a490ef231c43b4855918e215240fc8d5103d006646a801890cb235445a486391aa221a349c8c50d25218646186928c0b22a4302442590c6109242fc8610849217642f842490432194212481f90ba1092159c8210565207640f82b28f8b207415940198f8a006287fc6e921fd1c063da870083ab1bb40ea48138dda204a23cc479221942e637590b8a1c70bd487150cf8ba6433a866c6ed219920663d28818a16b0b8485a508f8dd2423a845c6e92115428637490a096931ba45a4508d8dda4232201c3d308050fee1e983fa8efb1bac3be47858dd61e123bfc6eb0efd11ee1ea847a8dff) (ReplayFast.packedGroup 6 0x181c339409f9f3a0284027811f08b63b5c0768047013e3e6c0918e8522ba153c6ab840507ce480459f4d578142013c08f85411f3a011c76b809f1f36048c74283d1015e009c0d780ed044a3e7c0f780590fa21fec11c8fa10052467204fc0a11dae3e74076804f023e027c22d80471e4e15041128d571ab242b48089163080a159c7cf81ef00b21f5c88e87c704da172c1218595012a100c23c92789f3b0284027811f1dae3e347d18f9b02463a148ae8b1b1f39022e218808b215d3e8e7c680a11dae355c6ac8029251e417a49fc6d9055920c63099252813f013c08f92ba809f013c04f8e0b012e01fc8f5807d084e111c7bf822523063e841e4802d0aea09747d185ff2151027e027893f013e3dfc8488445106220e47cd5091809e01fc04d8f270106089404f8f7f00562d9e2ba81e907be213442787ff0fb20704587c00d00a524fe9388fa0906311147cd842b009e13342638e8510623e72088c02b0221027e02791eb01363c9c0f4809f08b6028476b80ed008e1504112804d127e3e7c20283fd16be4244587493f83e601643eb87d5223a462c13691c50301027e02785412596466c02791eb01363c9c22081e90052186402b8f8d006a028476b8d571ab2014c3e887cf230221441f9809f251e3e7422f91631f3613cc23e84b707ce3fec2f485ed16cd027e02791eb01363c9c0f480291f1a00d402987cf10a21f5c88e87d10ff61f748cd83cb0a8208940268f9f238e080404f9111127e2d7c13680131f4648341218613220a3a128cdc04f0a8247ac1e884c523363a1405790af041e021401351c7882641328cdc4411aae356426684d31f36417e7ce845f22c5013e0508ed7029604c47cd8e85009e3e7482f91f51efd417e82f804f0882466c70580972405466e0988e8501423b5c0278f9d02ae052c7cd84cd01da06043f887f30fba440c0848005259941ce3928642a0cf1c5c3ed505f809e3e747c6845102623a140508ed702ae052c7cd84cd093e4a8258dc029251d027e014856f24f6417c0e0404f82963e6c0988e85099a355c0278097013e23542038f7f10cf120c279887f214e4b8204fc04f012e027c7d087e3888e48da0ebc02d20cd027e0a58f9b0fc63dfc7c683cb1ab2355c02792d908be459c0b7809f1e4e460c0988e85099a01d430c805703ae089412e8fa30bfe4b9412941d78c323dfc6ac8d57009e4b6422f916702de027c7939183012e00ec040842903ae0b3c07e806b210e0f142ba8229153d1f8e027809721364b2c6ac804f25b2355c22f916702de3e341e5809f1e4e186402b87e283af00ec0eb81d1016e216a3f1c14b1f36013c04b909b08820f4422f916702a2460c01d81311d0a133403a91c70412219c01387e32519013e0a58f9b02623a142668e0b009e20e47bf4b13a0e6070241cc02b09061f7e956888107b9093e04d8231049d10960b7808e849f093c0408091085a007410e4111a5be41ba027c4411c16117c0508ed71aae356407684251f421f7c023804f2136026c793860d03d2494441c92e7022210147fd863f0c86097410080bd0d1a1eb458d404f8052052c7cd81311d0a13340508ed700ee08fc46d8f2702a207a40c087f10fe61f7488181090016013a3efc4251f42117c6ab8d5908820f4411c860d11ae494441c921f09be4b9c20986b10c7e06cc2ed8564884b028476b8e0b01da11041e8845f1aae35643ef809b00ee3c9c212804711ae483c11481e9162641341f383ff0dae12342ae86b0962700a41e8840500b208043e88b130ff6470405b48d789c24af2212c61908820f4422f814b1f3604c474284cd00ea3e3402b83cb045210942fe85ff08763e8c12e821d003a0442212c425103e420c45584f308fa47b47fd47df81423b5c70580ed08820f4422f909b0fbe011c46d80910412083405b843b0a56297a3efd09b044a186422083d11c16052c7cd81311d0a133403a80a11dae3e341e5803504623c9c014805703d20cec3ef87d110ba471c8cd801311ad4b9e27084df257d4b964598820a3eb120c968800523e9217e42a885ea28f00ac8a383dca5c721ec43f905d214e042400283dca5c300b41ee52df8fa215d487683dea3ff02bc8ff877aa5bb102c93652b1a15a12440a592b12145458e1e890ad0922404426b814b0a22145c920843b0a8a458a954d2a90a2d4b6e8b3839123054b6622f817122cd4b5e22c91dea5ab083c01352d1a5a20f7246ac45b00820ffc46a83fca5a7111409c807ea5a3220491252cf85b21bd2833d22320e6419a966c00b00a10e3e38e838f0efd4b2e11c8fa0a593218c29252038076101c22d9202a58f117c0b69166a58b22a439c52c3847e0202960d2bf06161c8a3fac7f503014afe2bf85870d614af630b843aa577110495cc23101054ade052823101014ab624184f284a715d493f41f5880e42b204fc03b013e094c0fa92aca56b124480880c501921b6407e82aca567127c29252b180ca0312957c2cf255b03f442d52ab81c612ca43ac3dd10ea12fa843c1f7210d47d6266928920ba47d2954c55f254f1b442c552a589ae41f2951c455103d4a86292888911161f7442a8109253f002c1f94253811e094c04848ad84ae22b294ec4b903014a6e0b78171059d094e1c88252a53311f491252978486024294ac135252702bc08d529188b641f2947d14d006a)) (q (ReplayFast.packedGroup 6 0x4ebe0238026a75b04c403f53ab844e4daa9d4c3d323594e9e0a78445274b08d404153a39d4e469a9d0c4370ced489e17c9226a12f0e748d34a8b9516428c04c8eef049e3cfc0f49096a73f0bcc0fe52cb8e861ac2545c24f1e7e07a45458eef212f425c862c86d2206211a84bc46d1fa141ae014914c952300d48624a8b9fb62a44014824f1e7e07a404c8a8b1fc6131c7e8844d08d621a4436886322063fb48358fc69fdb116c02388db07fa054424c85249517026479f81e9009a466c0b38045151607f4179909705da15247f681a6a18b4e044674a998b862a52548c24f009a4cec9c8824f1e7e07a45488fd108da21b48818059013203b47774a918052093c79f81e9151a2a3c7e8846d10e221b488e910300a6016401980351f8e4b5c121826d04e2089c16e825d0d121a2c2e085db0f5a1e8c5488a97153203b42d190c525951f2601481e908da21ac438886d0ff64474881827326d6014c1d18399001a00c401981bd03821f1436287c8a733025c9cc539d88e6031a9cdc6130ced4e6696b824f2732102412e8688a733362446a4657808e21c432b88bb084219429cbc4990805095612a809b25ad4e560748186a727118c44f84f4a72317941e2538f84aa4b5a127c231049d4e3607c8eee9fdb3fb40a181451f0e1d7c7ed873115b94e2e934849701894e260f78058a70f00742c983fea4f700a493d53858b6e16f43528e351b320b1427187da87c315742db405587c201529c1c02900a94e067d18052a6ff00d483583e122214df611a814300f94dee09391d2a6f3011c46e5377815a03d406348b7811e02440a88243116d4dd622f808e8caf116c43888691176218c293852302a2126404a84030486165432b53738336062446d5371889e11347f2520d885648329b7c1cb0b47155c2d1536d86b21d7a2d9c461008e16cc1ff424f81360204213824ea6d70e74139488d806a127c44683f2a6d313340918108a6cf049c8a8c4c722a14d9601583dca6c7102c1f45361806a0fd29afc3a5030d4d762bf85872276143a8f1c72523c54d6e07184ae816b02d423d535981da4d0a9abc09926ab059c46d4fa189ae15147d053538d9e0bac156535188820f9a901c13924054d067b893411e994d3e019881a90df462c437534d84fa08728cac3d323290936019824ca697155c8305349808e116c1fe521388b2484a9a3c0db09614d1616382b702014d0e02c910310da11b244ac89511954d062d685f6a67f0544827533d850e0f0299dc5f304014ce621e8ffaa66f14c41ca878298530a4c1e08555184311140a78082983b1b8417180cf1039306e03485f30825305e5568ac906222aea0a3c29f053a051a60acc151852306c1888c20982b305460e831d182d305618b832918294cd621a80d581b20354013533380561134998d31b07bd4cbe0158050a65b08d4027532b853a0a8c0644147828e0ed43a88368a65307ac60153278afa16a493753258af644ea991c0df004d4c8615081b322754c7e2d98402a63b1c1496a873b115223a25f3c56f17cd11ae226846aa637442c23352cfa2160f6a76bc6bb259d325e37686eb0cd932461378057223a3b5a5a0cb411917322c64b84b91921322e25e84bb191532265f58c810b92322298cc5ff089e207a294c151093214a2882d10508d121be4378468a62f028c0365315899a13d2989c4c7089a2172988c4cd0a33048c95645138a2610ac28c430986120c2c3bf40e181c2035c036530f80da01bc0e89064a61b101c46a530b84724c263068220a60f220427b530588be459a981c44700fd0c16216842b060a046c0108220a60300d41f952ff8906119488583dca37f46fc8c152fd913e11a297dc46123052d2634b86fc8c8b17d45a4463d8c7a10b432252f983b616e2389c7130e2a10ea97bc3810edd4bd62e185a0a5e709840b28092a5e3102402088dca5df0f4421e843aa5db1c443ce8758a5d71c3c87d52e987061f6a96fc6bf09de1cea96bc04708b6024296ac7050edd4b36774872d1ddd42e63cd83930cca42e2965c78b257b0ddc1d54c878d2e1a6c29684af058e1e02641c65f0f0531fe1ba83aa97db443c3bf4be998fe2fb45f485c317cd31fe64185c90b8e31fa641cc870b8a320a95dc41b10da119a950c6070c814a363888780a4b3135c22e843aa4a7113c23348598b32172c3e38858a46f3e7c467520f903e22ac3114f9b89ae3e6a906c4390c7d480e26e8510a403052c04151f5892a472a857c131215d47b6881914ca3a33e8c23251c58dd217da8cec5832451466e22f8167011d458e4358464a20b207c43450eb814e229a854c029212349ec82fc8cf1f471f644394fa18e9a143a7cfc85510d93e7644f84f89f37117c29d4f8d8c423dfe62f88ce9e4f491c8ed4ed790e2119a742c4cd10b9382e04b807e8ac30f4c2b0855d004e10041ff845708f1356688e82729aaf151428a411187a64b5a050c3c921d5027e92c86b0809f027c705804f023e028476b803b012e01fc03e8429085611147cd81231d0a02bc96a409f809e028476b809f088a3e6c0918e85015e11047bf802b088e3e842148427022215d41ef884d0ffe093c0238f27004e08a40f491c096cf00ac8e84111813e111c7d084411efe109c7c6824f02223c9a04fc04f023e01fc04d8f270106089404f8f7f005608e45b38fa0967f) (q (ReplayFast.packedGroup 6 0x12ae06d84ab271503fe14d829701fd3e9684f866c9f3315742eb90449f17101c1f44ee38f5643fa746c035265d385e225936084a708a4129413b89ba04ec28b43038c1a0c0c10f4ad38482020252fc49f08a2149228cc2f70df911d62cc8af883e33e949f98ad308ea3a340f88e1714be1064226844b1f6a3e6493384071dc63e2c236886b2302428c28c8fac94bf4fcc52f90a31f59297e232886b1f7605d44398ea723024fcc56984751d1a07c470b84eb02461334279847d27ee3e2c220840b080e3fec2aa908b15d612dc25e8ae30302297c06d8151260a12ca9fbc47526223a327ddd0ed1dc64fd47c59273088e42047dd53f5888249ca9f9c1f1012e385a569c1f11c2e025c0f88e1727e645b456992670a994fce56990a30aa94f66012821ca753115c21d51698462029403e447583e2385c04b92c7160e11d48c1813100fe11142238551049e09743458ae888eb07c470b8097160e4b1c213846100fe020409c8551049e2ba411c868a83e307c477184751f764466223927288eb446423a8f8b009e07c4771802b01324ea446d8f9908961194435886910da43b4428910326ca45a41f953a983e23b8c23a8f8b009e059c7da91e3889a46be232915d90d643b4840511988ea3e2c02781f11dc60f240178009001600d47cc809908b6023c9ab815102be3ed4746844d09a6119443588690fba218c98c810f1f7b19d42934f33890648926b7c0b9004d13f627e843a9ad7131c27a470b88761b0e1ea91ae83e33e948ae8fad088a11d47c5802b1f7a1194435886d21da440c9b2847d029648042508e8d03e23ed422f84d70a2e45347cc83d3087617f431691e31f751286222814b015e13743bd80c50a2e0e6636a91f683e311d47c58fbd08ca44648ae8fad214621ac876936500560f7c36188731d4e21b4881886910c60f246b58d6f09a6055c42e85250a4e026c2ac846f0e163ccc34980ed0676128402c8185006607c41cc88229f7b45747d6844508921134225844f1f6a3e649d48fbca3c711140a59201044a11b4435910121da188c8f19364a2bb457408f81231d1a4fcc22693d8a7e711d47c593ef80564bfa8aec4751f16120c5925147805e451a88cc86d220621ac87684751f1601d40048e8d026202bc8a34fb989ea17f48394b25a6ca212c853908310da44623e4c13122b911d6220847524e63b8a23ac475164a3eec0278d6b1ade026c79982290f9111d684d8231005211d47cc804f27d63cca23acfb9209a47849f9857d1e664d4436b856727de3ef422d8474a7e72c947dc868f15b14fbe9bc8fb9a13608c459293ef080a3ee40268f330d1e07cc9f8c20115254fbe84d804f1f3208c479993ed80524fae0f48a909ae3298c6b6c4bb15c9185e36686f888eb2c947dd802903d211d422083d11ae235b421d861723954fa600681c088eb17fc1148d711ada131423a86b109c2139c93f8fb51d1a22bc459845500ea416c41080170381477e1e8848909f6477a9f3c3cb098e114440f53e58ce219bc1ca861120bf14c43c04b25a0be2c947cc8035087e49cc77193e380520cea9f0c43f1ff5417e5928f9920be013a9efc7650cd94f7611c909aa7b700d447353d589e6446e22692fc964b446c5928ee2a23710fc9394b25964a10fc7fd85831f7207bc597d359009d2c969ea8fad009e11f49ee911b0fb24f6c05e80c1027a3b8c2aa80ed14be01645978077036a2c929eec11f27b710fc041823f1e6608948f5804f1ad635bc04c87c91dc54f668ae8fb4a7af183410e53d5a0224f5421f83d11ae235b42c3857f0c1244ec22d843aa7ab13641e89290a43b101c1f34115822a4872589cb1307bd4f4e112821ca54711cc25648ed898e4a8a104c567202102de10480b68ceb0df438782fd11da1dba337c675086619ba8a8d31910f6454208bc0af022d239e22888e6a7a31c2439d53cf8d8a0a9a9e6c6b70b924f2e17086f4a793209485d46458d9a19129e3c6c1054d42762f8909ca78b0b949e1c6d505594f062858554a77f1b2437c53bd902a0a9a9ddc70921f54ee61c98782a76f1e2c3b8c7050ee14ed63658b42a7331c3c3b842eb8d9e0bac37f538d86be145a959c3d307aa4d1a48ac915004d1e663cc9068a20f0bc43d09106960f057c096919700fe006c213808e81c30e44036806f01c203f40e882ce85e70bcc1674a8b86ae0f0244ac89515162b6c7114b05898e4aca56dc25d25f522565458e232732225254ac22707ed22567e88feb049e1a243458a8b1c4600ec7e3809727664e345458e230076025c9d980e90f0e1704227824f1e7e362c6c38adb0bca17cc2f785db276a11b4434886d10a221dc582859d152a2a345758ae705c21ae42bc88950de92a563c387b90f5a1e8c54a4b0595f612dc1f84a958b3e16749db849d094612dc54a8acb160e2bcc58282db07321c143619060a76f0fcc26080370d724edc37a88c911a2206c44b83990af22b129dbc1e705be2a2256dd3b71516388c04b803b0b82113c1278f3f1b16361c03785e70bba17c456d8ad515ae11b45698ad10d72155c2cf88690f7212dc2bc8851157a0fcc4498399074600dc40d53b788fa4ed65458e230076025c9d980e908da21b443988771d4e12fc24f8fe3258e117c74c808f02a2060408f812300fe11147ed53b380da17cc03553b190d2494a9a7c031269d) (ReplayFast.packedGroup 6 0xf246cd844b0cb23714929886908e2167611a946088e3371465e8d250dd61ba436f82c9057a1bb43778d6707760e74560890715922b2c5678abd158e1a242f285f30d1619242ce8ac515121e1c40f86b7279a11c438688ad8f9a2322440c7610f79196623086eb0dda09749cd40b7816e19647ac8adb1eb617fc04b8575005a2244112822d00fa05240274659816e22b404b8adb285e519c8c191fb04ae102432c9459117251447fb90232102127c422888110c6013ca1a83051d61196696d80970076010ca2c8db50cb1519ea288097084e117c04082351102013aa28d4591e15220685194592036408c840888126cd50be56d83d90d120f14a288097285d5146a2c9028a85f15b457851fb80760f64a17869d0d5a47ec89152d18eca19da050c15123a5004e840884520ba08a401680a103ae108400952c9800a41749b448ad816e0f647848db1012e4b2446a8409204e0f140168571115a428c2a78ae6a593025c7848ff5005a2b6c8168453115a408424f90a32032120c26392d107ba21d40bb92c9108922b604b92c71d5e428c80c8483099a048c3ef40b7a8a222b405b5463899a4c62a2cc5ff28bd513625d8a20a2a317fca0a886908d535c642688b30c4d35b62639150915b4aec4568d6d235d22b695d8d71012e00ec22f80432306097445691251a92020401685750bfe51629fbc575289935c695d809700760f64036840d0076025c036806b0bea17b49d9946328ce51ac8438d7122ce48d421393f69ae3038c6b88afea8d7025c96d842708c24fde040822527ed519e04b845f25b2010c8435463a24615d451d545f805a15d41148890a7ef42040168575214e224443685ff08d63db28fdc5910aea28126b6c44b089a3d22430c09715e22b6c344473f85460a7406340b7812e514405b8efd089600b485192ff1e2102dea288097016e3d34225802d25fe428c7b140b7a8a2519ca3180b703c2025c01d846d10e221cc88e8ea70e7e03a4034945f084e01fc040811f044a06048fd826c8e7f07dc0fd81e10b82025c01d806d2766298c2f685f515e22bfc35b82e310c2109c03f8081044a4dac13983a50dea2ba4465854f0a1622a4275873f1601218601d8097123e448c96d916727ee35b205bd45128ce2b6c430803b012e01ac074846d10e63a9ca358427085e01fc040811f0302054405b808ca8d700ec04b806b01d24b6c8b3918302a2035ca36825728d522b607e88aca8cf518c22f945f012e010c96c803b28ce51bc84385f3123e448aa37c03b012e01aca38845f2306459c0a8804325b2095ca375471889e112c807546f81d2119c4398ea728d651b6222807f023e0602a35c0fd059e36f4a34c02d25fd519e22f9184a8cb119c89e826ca8c72b6c344809707b2103456c5461829201f2a2fc097007650bc485912281eb03d405680c4a8bb233c885d10b2445516e08f84f2826704cc08d5459844a2242a2bc49f286951562ff9414a637035c16743f784560fda089d08108964c6a073c0f5015a039a06ec091085e10cc22f80270446023406e8112a8a7055c8e9545180760f4c891809711aa10248ae8097289e00b4a0290378906428c81b544f805a15c4a01d40307bd45768ae846ca577420401685750452429c95d8890a89b17fc448544b8a9e31eaa24c26f23ab05448ea51d38242474aa13c17104c223c26dbc45b284d094e459825315b636da477c22b11dd456e23c80268027004c0d7915b021d50fe266943ea88f44dc0fe5445874a50cc90c520f8bfe483a9c6c77b0262111426e9201271a1282a21d367060a013aa20d4330c4d50fe09184f2a87b21ec9b3543b80ea13342329439a63221a2a1bc465002a21a203cc4e302da117c12e80950126006c00f811900f245daa1ac15709a61492008d05b00220702a19d43304e544a69b3873522510c1611a8137060a020aa19d101101150c605781310189505603a941482270e340898172a85f00ec04b80e1a2ce03848c1542d8262045aa15c12726ce21f48e9532f888a4cba94ac74b2275109626e92948087010c212542987a6104448554278dda1bbc0238402a84b113c2269034a847113c2258e32a84303e442d541f88961134716524b8c1a492aa0ec44f08963bfaa0dc6ed08055066206806ea4af110c92b5417889a5056269881ea82713342638eaa8217134c0ab810aa8230a8c14f811aa81f05443b28526a81b159c998540b89ce48faa04c03b013a45ca910c22124420872a03c44d25fd50161ee9403a21611b2a00c86b08d54ffe22187570a2d4ff622f816701254fee34b86a50b1d48b6889922ca7f321b423553f78dde038c16751c58dda4712432c86510d145f622a917ca78b1b442c74b1381ea216a326d10b08d512ae20d864c81bf037c25546a1805a2c4a2b0c6a10ac141e621c9078a4f349e4856512180ea448200ac07500292236228888ca3ff47fc9f95223805a488a9dbc02924450c0e11b830295a7111c5694b0781322c1a9ccc377276d4dbe1be9398a64f17149b7531f88b24c7a30ac615264d46fe04b91bea5d70df497552f388c24bca462c5c511894806222920086ab0d549e253f388823fea937c61524dd4e2e06d90e888f31bbc23c50e38d96438a9b0c3d308754cbe26e9194a13f115c1e992a49f77442c9294fb5898e1492326c4c70c9a3eb623590e70a4d))))) (q (q (q (ReplayFast.packedGroup 6 0x39dc8a88f64990b499c04c8c8526fa478ca2c8f6a990b478c8b6926728b240d2432c01310ca46bc8a5931098f34df40928f2e90cb499c4328c79089a51a263cd03d089e51a2432d16d24ce02646df8dbd284a00b4231886b21da0f74911847d206e229ca10813d01ea109c96d90868027004c432809925e6097c2309265199a332491682bb07b22c1c8a58dfb223e00740238df7081e09749be93fd229e37cc6fe84b30fb61cd424f871718f1219604c92631c01004e432926507b22244023840f23c6004a07bc46b1f3e239a009c891003a2c1c04c92f308c203dc009825d0c264df49fe914f1c1e2e1c3ed87350aea4a0438b8c849bab317c231401388c2026412e93fd012637547258151002503de8a5809901ee390a432d26522964cbc7268865005e011c9708e3110a6239a432d265265e3934226914b1c8e0264979825f08c233d467c83d9011e0544079886511123ed424c9245093e38c2997d14b26ae38c42259311a2c64b86723848321da4b82944c3c515e1470e7b08f470b323d928d7c44f089a508c9ab8e4e89ab383c7278dd51c8608ac26a519580ea1334907465d844a4654840857528be21342ff88b30cba385226ac075099a13528cad4591c914576115865c9ed73ecc840857504521cd46b848918132447a432c09921da04f488f801b005a470a0b2c09901ef09749fe407388b60ffc46d85b102ca058c84380f700e5213e2cc85ca8fb3097447845478e6a151a32ac02b27d515ae92988650ca912869328688866b07440ff40b798be189a050c3850779022e05b80a10ad60cd47ac8ec5210215d442688b301163d4c250822d0cbb1cd431344a1809e19741828e7481173d6469c8d37088a22447aa87d91cea137409c830521461284057808b0916124c92691ee8fb3420442787d9108a41740159201265a04849448d5d80160cea448c45f09ae11147ac9081109e1f642ba802b0d4208b48a68f4507a610ec2fe88908d434e9c02743358ad60cd43508f089a8b0e7c7864335866a15ac3508d4482ff055c0bf4d45a04203b40f480590fa21f54876918b16ce40649008235009e0e74a2981851d5e05448f24d41a6ce049c6ae4b0f8fba4a2219ac3350d4215aa0bfc12102fd22762ff8453103d1da62ff845310b91a8601590810aea08a40f4884f0d421f6458743358ad63c2407681e900b21f448768b6720321da407681e900b21f548c593a7009e0e7419a47698f923aba32ec123099a20e22b5ce3d1bf215aca2c8e3e8b47127c500456b88c237941ec856b1c724204425918b2106168c71b84c726ce4ab40278123060a37422d1c6131c7211149d3804f0b46137499791771c52103c1ea849f0ca312b450045a39c72514c6e8456b88c20f64840884b210601e46e8856b262238da2b5c613088a135c9d3814b232a10ec027840f0242251a26ac735241d121e1c48782814302dc0504481889e46ba050d15d014107b60768874814302841e48e011d9a00ac32e8f77089e03b423892ff08ca3d347b1886b10e221b422d84450fba43b445d910326ca0f7c19d805908fa12042438009001600c4019938d2402052c73e93b70ad607b426a8f6b2512048411a8f2e89ab3d341e9844f1a8a350426b843b0a2217f42a2885d1ef2135419b889d0f8a168c3b48650a35b055c26985268cbb0284700802b1d9a0f6423080ed08e23d34023865d08d63dac922849910ea46b42418f62a35b0f4c22291aca48b0ff420185ad082919767008ecd08e23d3402383d301da1184015886b10da43b4881887726ca0f7c9db8b6700b211f42b38f711ec607842d684450296100c24c8207248a14bc260925911e21bc432e9340a8d716d420140a1a5760282a33c8cf0e1b112c435886910da43b442891030e1a4d92922c44502964914288542f882a0ffa922c4d7040d0286a1780a1248a11b2a31c0af02e549164369103005607a4029800d00b221ac87693650ff649145b38f10a48b03a423e81e900564912a2ac46d10d643b45b354518296144299fc4d7267d503e230825d116a503c04a5449889a5152103c479019203141748206a3ab47540c2542f81424a4e949846ca67f1514288529390da440c0f48846a48b48040a582252489355e115936a906705f45b24577844a480220ed44926f50cd609081868143028495d8dec85f701d4a31415389ae355a050d2bb005a028472b844f02a64bfc7234153805a494c43590ed07ba11f41ef85770ad621cc7538871223a20cc67b8cf324024e341128dd9090208d4709839d0242474c9d5815502a6079c0f181b90f8a0cd417d8336814311b4016886b10e61f7441990ed1d4e0f7423e80a11c8e09749498e13044e0e74093937b030e05440748793209e0be400d841d06694a4e309825d060a08d46ec821f043a048c17c801d267e473a050c02d10d643b41ee83df10e63a9c438911d240220cc11a8e13275611f49c68dd9240208d47098121073a08940dc833505f202843c951fb8b5a100a8f6c22b237b1cd4746c5ff0c45371611587351b67049c8de4d47888a052c28b4d2589720fc265ec13125252b2e9e688d191422342483c52f0aa51c3698084b91d191b7e19b889d11891926862925288e300ac129c8cf23da21b205bc0b708e236cc69c908104a62132238c0b71b6e11c46a381131a6911c695d80971b6e) (ReplayFast.packedGroup 6 0x40253dc29d0ef629ea52cc09714b12aa62838b8894f734fc68482bf05860a74682817302ae2e9a4e5ca5916ea15144e58a7b154f00eca364a7b87a2342415082a31992009c01780471a66112c232886d22064f8a4e5cd3b1a121a7415a86af05860a7469684970906313c4e5805f199204040768b2a80bf017c8914a5996ea1a74357829d14f634ec52c8aa71a5a125c2418aa8954f2a9ca364a599a120ad4161829d199204040768a58954f1a7415a86af05860a7402084b115562a9c030840b14b21bfc25d8aae94f70a7c2a284251a7e342415f82c3053a34140b9815714f52dd65ba86a90d3a0afc15a8c1f0776349c8518b7d0fc61d8260fcb750d5a1a740a4930323d6350c2c88d2d0aea2b9a5bacb75183e5264a4fc2b505860a741518149293b0404061549b8482445aa4cc69d0d5e0a7415181492656030c02d946d092d307e5ba82bf056a053c2228b89183e135c28a87510786504611a9146983f341468482bf056a0a84161829d054634fc0b9815712ce030c013805b02012e2626e941096fb0a7c14e8b7d1712315c1888c5097130a7c14e83170652311a5bec29f053a312c629831d18d92dd669382bf056a0eec14f829d16ea312c629831b06322e2403b8c2496eb0a7c14e8b75188e0c9c1928b7d00ee307a5bac29d06220c541898c1900ee2dd2a4bc0c505d20322a4ac11511e1495e2c09256a06b011c22d83d32069456e0f785caa07340e47065035a06a4e1c8ad5437824650daa49c5d118f51fd6004800f26310c1e3fa8058826702bc1838132a8f3049ca3c54918ea2013aa47c0e32456145aa46c39511e13dfe39a8f7f1d194c962c093249f1b17fc7c6548b8052094aa44c0b10191521e21f83d1029a1d5c856849120224904a42c4310a2d5006989940098bf317c93f548382da0252a40c72509f1215642a93daa8ff183492852a588be4a92961c44725854dfe014937ea8fb02bc099547b899a048c71a537f83de4dfa42fc3cb098e217c9ed4055806a07bc02a9110a8f31cd427c5477915649faa3ac13123d5404e8098180a8db0f4489153f9a3d601b405e93509357123c7fd485590aa4fe24d1c9a3037226aa61ccc19176206e461c546181b612ca9fbc23b28c14f16443886c9117127c0ab943509a60484444888b0fba2154a3681088087117c02152af805a4fda911c3d7085210dc32093c50c7d193632692228c5b1d143a9862d0e152c4e58992aea8e7035c0b9422f845e0872a38c48b01620312a37c35d018d2a6e0dc8a9aa8db002c4735463a2ea488227ec4430c5a13f2a2cd353018d50e6364875ca84b08cc32040f581ea032415182cea7fb10e428b53b78362088a095c0af0256030a9d8c34901911f163a086b080730fcc01c87c4a73b4b8c62fcc5f24a54d9622f816d011d42263099088a68341a437e86cd0a2d022e14e808aa65f1de48aac25122a94c461a080c291031a5434f86eb11014c1e14f82a104454b8e3978e8ca5c322ec4389252a503420c27b440180821002931c349044147e62d5926e9ae335c41ef51af898e13c2083c151020d45cea1c9252a2a300840645147853a0a7c1b2503d884213c281cc4c71c1d40de2049172a06b011c1fe4e358e5a13d20d4c2231c6a06a27ddcfbb2445401e28283689d73006c8a34eab88f24e742574dc383c248ba536c06914d9135626a84ae9b8307a45f54b258cea2bba056c0ad28c5133e267906089a3180c268881e9613076c2de46538da216421eec44f0ca5022e17282ce8027004c04583dd16122c1c7578e7528b23ac2584c3dd0026022c2308099160e3abc840884510a209748c193fd25ae374475593db1d390f7604580990026452c1ee8dc11612370c5924dbd890636f26e0c3dd0116452c04c801302a2370459284cd26fa013c092873509064b8c27b4dc18116059c1ee914b0132004c6e08dc3899a120c9be804f024a1cd498390809b834054840884510a2097488f92d7005e239c7f74dbda60e2d9a1eec08b2296026400990190906133401683dd1096420c9be804f024a13ca642c455282931e60588496964b406ca2c8f5290cb04f4061465da6fa013a32ac45f02ce0252329c5ff0ca503ce89386268027022c00980f30caa19741e48b07229636f48a580f30caa197404c935710ca2d9c853886d08c6113c2258f4e90cb00ac7b285ff027a01f411291f88cbb05948f1914b160e02647af8e7916ce120c266884b210613c439a937d1e55195695d80f289ab11cc06240f381e60264583914b1cfa3d8c2668b670906212c8418c7909e503ce01580f3089a4bfc26a40f3a29600ac07986550cba4d5c81e844f25fd1976015947125fd1956819903926ae494c3868ffe81e7452c583802b009a02641ec846125e6097c32a81651b86370475c848325fe48b4592844b023e04948038fb1008e491407982a908f2030a32ad03326ae19547ff44d5889a119c438911d2296026432a8fff25ae090c09e807d044a44aa0d3c08f0036030c17281a68027022c1e4801310ca32148d784d51c062c1c8a58dc9287637ea26ac865002632148d78099160e452c32e91e307924df426a465da2962c1c04c845f02ce4d5c8cd8043003a4df432e8081085610b41109221170e1a9c2588542990b0f24933916d160e32146decdbd23c639e47b68f6b85f64ec26decf5f284a)) (q (ReplayFast.packedGroup 6 0x383c0f488a71c1e2cbc76d52d38bfe4b9493f52b58d56162a92dc229038148de3368fa5158546d61d281f0a29f422c30b8ffa8127447c309825d003a007c21d8093022a453a8d8c02b08964bfa8b7c52f2455449614e82e72225432e92480c2a0830d5c803c34104413e8633283930efd3e7e65b8f9f19771e3465d4f9f8f1231ca65dc78f19751abe16186af095d0cd613c82ed014109ee13d83349d3f04c49384d8989224e326b9c2350a8104ce27381329aa73e2c20380411a7f15845d3476381321d8a42bc8e710ae297a5bbc09725a504ee057813509224ad45bb813a9a67131c9ea4d178ace4fca684d3f30a8218e428b4d05a7e618ec23e925a99f7474419d4cf5892a4fca675c45d0cee19c43bc868e99a3138c1e993a8999309046104cc3823e49c25c4d20102962e2265fc03b26c9324622b804107fe3e640374c4f829201fa097c161025d307e22e932e97db0f4c1e8840d12152ebe8b78b2c975711944359181220237125d3cf8b241248725c8c8e30e712e263168514952f2da403b8a9696fb110c7d0456383b2158c2dd4625a36a18925bbc14d015e4ec42124b75827a2cf605191ea902f0a9c09487e5102d2cde3da85e30df52cd617886cb0f6e1bf236fc6e50aae1b7a599c6af0d3a125a06cc0d701b2023a598c25d20812cb61e8843d24b12cae0488391011d1c3e38782fc96531b3437e4b1180be35e2568d2371c2d2b3e1c18722959b011c22d83fe958f428c09e82a38d3a1abc14e82a3092e0322562c45d23612a6e54d8a9e95672aac5594abd8c0e110c92c4ab5849e004a559cab3049e350a559caad150a3622432c05f053a0a8c07c886495631104096807e955f47cc02f4a9d887e2a72556d3f500bd2aa622088a6953b160c20283e895130a8414f8830883310642324a87844a021245ec4190fbd021e11b808585420a7c984405f9556021c042805f150e343c13182bf056a00ec04b91252246020411a88bc950f017c542c263002522f61dd8d4f0d5b0e7448440878d5a08d404346ad810e017c0428aad0d5a098c15f82b507760b040fe8225047222f40f4829f053a2a145438311151122f66a792bb1ac51ab613182bf056a0eec16081fd0d5a1a7414e8cc319a2089c1ce8a9d155222f456286390b212ab60438077154b0ad4161829d05465272551c3271775021e55582b50582017c13181fd010a0a8415180131b12336411481e9005225c454893af1ae502160428235010d29f60f98a90917b0a7c14e8aa5156a0c7456640859556017c53e8263057e0ad41dd946d117a2ab401d805f073a184c21c826305820ad40438225041a07f45448aa3010a07a467a4aa383d233ea042c05f073a51b413186ad05820a7c14e80470b7e02145518aa5156a2b24563831d0d16193c566879b159d02161ce8225056a0b0413181fd151251b40238aaf07960a7c1518085023a113c0f48cbf287629ec6754aaf83d2337a556d46d154e2ab2043d46d05420a7c84d8087043522f6555805f14fa098c15f82b5077651b445e803b155b017c66881e900522a440238d52917b0a8414f822304420894a36826305820ad41ce88bd03fa2a241ce82a1053e088c12181e919ea0fdc4049101053e0a84110822504460a7412e808719f62aa493f48bd848622f41ce8c9095570a8414f930a95130a7c14e8baf216e01dc5444aa9951206e45524a7da8da29f401d8cc294fb51b4014805f03d22a440238d1694f712443514a59888a4ada4efc2b505860a74151814b2146030c052810093970a8414f823326111cfe23285099f3e4f6a07ac72509e9017e127805f07a6448c023805f9a6603d45ba85091992153c35782c3096a34cc69f8d09057e0a7c2128d0502e6055c24f8bab14fa259402f450981ea34fc684829f0a1234ec2128d0502ae134c44646a382964caa284c04d01ea34fc2848d09053a11ac43591810fba527c69381271ad6489418e847d02161dec68240f58a12342407a8d3b0d4624ac699844b08ca21ac43991811d4e527c3e48d271a0a049c26684f309ea11f419493950e7d24ae02383d3224522f61e9804122451a8e351803b28da34b4363c013088e382a351c0f51a760afc15a86a30f0e24ac363814907751b1e39f8509053e1b1ca3691231a5a120c4ef89ed0622052469346c78a120a7c02d806115a22af455b86c705a60c4486588bc925703d434e86af154e125a351c0f50aaa2dd207acb75057e0ad42a283c31a9624ac2848b751a120a7c2128d0501ea349c1d081211396052c5c8831d16ed03d616082bf056a1a8c14f829d029a401c07a49cb85820afc15a86a3053a142c28280f492570ad45ba85451a960afc1e185091a120b0c664810101da24aca4f8d2692570a7c14e83a11d3e2cdc59e831b0a162c32284cb751a121aa434e82bf056a0b0c14e89cb0786352c2848cc90dfa154c080855501da2ccc26b844512562ca43c6845f08762cd4598865b0efd142604b89cb1a960afc15a83c316ea0a74552829d12061aa434e82bf056a1bf42a98555155e135c3c7878d15622acc556850917d9272e5ba89cb14b229ec6648d3f1a120afc161829d1556153c0768aa91a0a05cc0ab8b1094f7296466489cb1a1229ec5558d3f0d3a0ad435782c3053a12bc0768b2d1656127c25b8d331666011c22d86ff0bbe100a555c2b50586) (q (ReplayFast.packedGroup 6 0x1f1646d8849011d18f635d8ed7258a232a0e2c60d043d06fe0df86090e92160431e41bf8c7e19042c0857b0f89001e0e28007037d352e3909220961f2c3c7b081e91c892c3e0f581ef1bf5222e2ba856f1fb12226228888a876f0edc9a8485789a6055c228945710ae22240058b0e991715bc76e4bd98d2e2f62628cc51062231b25d6c52f25551aae35586a509d118968c091010c492d1e94088b090bf114442f4b2d81ae14c40b947538ea6300c2e18c048ea717242e38ca88e170524a4d4253858a0adc0fe415f84724802081cf5d02063dbc0af8f4308821c2c1298f670296124426b8d0884a71c2c11c815f1e861504129846c8e8b4b9c906425384a604c473f80971c0a040c7b7845f099a01d408f870b02be3d0c22083d11a963534435886d2302440c279847d27e64b9c2c1873f08763dd483f8f7b0bfa003c227885c8e173de40af8f4308820f440818f6f1a96353422f870b1ece48040a584912022135c97785170abe1c4c368875b0d620d7ca44470ba0c23b440818f6f0f9239fc0af8f4302461334236886b230213d439a81f10c5b05246b9425382be3d0c22090a3275a47ac84d8c4f1ece39fc08f822503e213341298f790e6a13d444188b31d1a024c7bd425382be4f747a1415f802649c48308ed104a63d9c0818f6f0f9239fc09184cd02be3d44467886b230213d439280750792112c42e85fd0026111c3f18077012e190c70285670056500a0afc1031ede1f2473f82531ece13348308ed10246057c41c8e0484a7004c22390611da2040c7b7845f1a96353485192010296135c316809724fa351c702848b0056094c30493611ea118a63a286290ea61c2a39fc60708ba49422adc6131659040e7ae844d02063d9c39f8f5120c23b440af8e0508ca21cc753855b1cfe193609187c08ab7040c7b38f5d089a156c7a1846510d646048308ed1060a07c46b281272531156e7ae873f1ea2040c7b3815f1c0a11349f7415fa0c23b4422d809722ce413c0738151023e04c47a1855b1cfd04d60af91608207040c8308ed082073d7409a8e7f089a05d439f8f510a3611ac434886d10c6440ca1a849902063d0c8568491202207d4202908b1c0a154c7ba8c8b2711040e22681351cfe11ac4348863286a1264436910310d643b439f8f5102063dec22c814b0c9a3dd497885ad1c0a3ae42014103820639fc09ac73f1ea204d40ba80af23ca49e47a184dd07a64a4400941038c8e05d439f8f510a36040c0ab90af1f523d0c0fa84051c0a154c34680ed168e2eb4864d34528e53ea626980751eba0f24900846b10d24c647d450af89a601d48568f4307923d740a5927122e63de2842c4c7113a50f239fd0850e7e3d0a842cf5d210a42363f18012a10b233c04b870d1c0930a62188c288e7f11448308ed1210a025c7ae873f1c094216220845128ea313c73f888b03e141b66278092a09f4c0c8275061827a446404c904f802647ac7a14fb3813247aa7d8c261209d3ea611c8f789f3f235c8c64f9585ce4f0a7c3c66b211936c62e9923099770a7417382ce988b0cbc1908c44886710c42198722996f1aec8648ed69893436c76b432586260cac1928c4898eb36c465b8cbb18e93cbe15c82cb0201100602084070fde01bc8598f9908013b7e2208e0a9d1700a48364e1383d207ac7084db18eca3e7a09dc43d0275359e1e892229acb04c48ff48d59256235259bc2f1166d2ac60518ab08e1f0df438741c389be070a073caa7261900f601e80e69ac70274a104d6181c645ba68ec05f1a3932f65598db0916f115445b45038a06477a614c3d12481195e22a86568fbf069461440a9800a02a238fc7190875156e24184cd255a1f7c964887a8007000c02740558052015224ec48d2319000e55a8f870006156c7098407215a000c55a8f870ab6384c2038041093a3b7c6b38d631f5241349a885610dae11b443591810e3e047c0918e8b013f123404f471f880e41349a886d708fa01042b084411f520f446b38d63244a13cc24084c5099a115c21d8e8b07fa11cc358871f1979156e236849d1dbe03b4436910300b207a41278f2e893b2ad49fa8f868007000c7d4849d22963b7a24ecf95089611942ad849d1c25156e436910320d63e5224ec00323d23ea2001cab51f0e110400192731dbd000e7ca844b08ca21cc753886d220621a4431885110d61f748c083cb156a3e1c6b28d611f62384c01a80ed0676385c98093db00b2000c00284a3093a12040e587c91d161334091810d021213cc42e84f5234e0dec38484850ab60b6c8304fb1a30211041e583d1012e00ec8f5811f1f623a2c03a84cd09e621742fe945709024dd422f815108764a74299852b15c53ec604b94749f5f05448574f91814e04f48f84f8388c2026412f92f3245922761e5889c9e574bf42794d5f88d211f484244818902025c6af87e31f61357e24080970c322ad47c18d5f261a3e44220804f1f66093c79592571f5e102c9b191e70bce2b6292bc1eb119e15bc9e2884e9f67495c7d9510ba216119a92bcadb09013b6e2bd92569c1f08e43214b2f8136004a240c4811c1e013c04c809b1db64a4c79544818902111c2208ab51f0512065978f2b25861202049c461012512067d88b2f1e5612048f08f828903013c24090811f66429c43688cf271e3e42984d1d120dd4b960f99358965f) (ReplayFast.packedGroup 6 0x158c2dd83d71add10ae08f807f084e10b4215867328c219fc554840d09022b741918ab68e1b24fc9f9453d823e02fc1cc851303ba022c1c3811701720ec41e0831f05d22bac49f870d27e614f456b470d823e02fc28982e926060ab49a9806500c61a643dd85bf0d062fa43a945f995f6020a29ec2e9127e02fc17482ad26a61a6c34c87bb268e16fc344853d00ca018c2fc453d8a7a047c289870d15e52bae08f80bf073207740458387022e0ec418f80b905d22baa579caa91ebe405495d903295d7047c28983c1127e4fcc56b801304a62bac577d3530f752bae3da86830ea610445754ad795de2b5c77481211d252bbe7c08e8102463b4a575c5bd17d12b5e09381251cbd230e64485fb0ea51c363868aec8763077418f808b070e067c1d88ad7017e2bcc29e924915722bac5778b6b0a7e13848688aed0646230a5b5c2e908ae2dac9a3442b884e10ac29f4af3823e045c579848126061d7c55c832315d92bce55490430d361a9c3ae8ab915be29fc576810509de0c8c7434ad7823e02fc1748af281170ba4045469585d20e14045c695011502e605c81db15ad2dae34d82ac96a7012c22c946a95f710b410f46958d2a0ab2579d3c30a2502e605c8289052602ec03e40dd885a4ff205cc0b921460a1c90040b9a3ee1b6405d80b90d9e03740ee8ad7033e0a34143827d0bf62bcc3a9811b0872087a579cb5f172606dc5b54ad7817647c2554caef15c6148453f4a999532309c0014a998e621cbc7ed47538ea63b7474481231f4d1d4e3a98e69024a3c3a3a9c12702423ad2030c06104050ebe28b8554863f1bac1c4808a8407068c08041db80ca412a0ecc7891801073e5af85c9172d037617482ad0d321a5405d835526a624fc2e081dd053a037404583af0712073c11281db03b239fc2dc41d98ea60a4c10181d918b22e7c6558cad195e0c7c461c78903e107660ec8af284072aa40f882030b8a2a62101cafb0b92301c3c48c0883b70ba4156869926a624fc2e0828f051a080c0ed80691902230c56b41cf85d217040e7828f0506080c0348c2e83b741142dd845922a9073e05d838905d20ab434c9353127e17040e785bb0b7211648aa82891cfd073e3a98293051201f206ec2e901724d4c49f81dd03b6073c06e8753051209fc6ca82e9127e4d4c0ee81db036235ba554caa906420ccc5ad85c917012aa6554831f16d217245d14aa998b617145e841d98b8e2a3a06ec1d901b9076e012843703b609e411141db804a007c0ed81df04fe1d4a0edc1db10eb10dc401c02504451d4e3a98cb5196107761c182e9055a1a5c97480b9049e0eec0cf818b232d03760ee8d6e808b06c402280dc8e1b13bc56f45af96a62e6c2908b9c83a7077c2d785b52831073e0e981ce89fb209c40140e7812e039a0f6c1ed076e3afc27e8aa91e4513f6386848110ea37cc01584fd1e52501c027470d90ea324479183b71d7e07b438693551e4932461db8ebf03da2aa252ec2fb28ed21d61db8ebf10ea2dd47914875876e3afc09e86c68803324420043b7876e3ca427ec1ed21450ede02783b71e46004c0f6844700fe047c01688bc876f13f40f685091be603b41db8df3080a3ea2284c40b00764fe227ec1ed23d6047c7ba94751cde13f4073803b1e4a112c42b8465090221ac434887326ea46043ee88511d4e05442799369253a4a7a27ec1ed23d6047c6f980ed076e104c46d815122a606021dbca5d08820eda0f6c0970a123c8c3868f251be607b427e8f29013221d475f450983da37cc826804f1eba3c9422585090006160c79691d124f514261e5904d0ace13f479485091e62494c7c68869044a0bec2a081311cdd14262258465006a41349a8844107a234a4693886d22061424240845d1ef210ec26f84e1231a413a7bcc6d71a52349c24691da9ebb013c0f6904d0ace4d4423e84fd1e523d7454e80031ef212042638f9f26f23cc27cfcc5f24a6089443585412302516a7bccf5d03da41349a8848d0882115c1e88d291a4e3e7a7aecf5d1be507b66f981ed1ef23c8a827d07f1e593de604c8ebf009e3de47d4d48b1e493de62028f5d9eba3cb27bac4c7099a12043e48e6e9ebb013c04c8ebf0b6703b4224cf7b08d907b66f984fd1e520f640158b670906429c436804f081e1194224844f1e62026402392451d7e12640f644fd89fa3c940278f750902215404b8df289fb16cc7988f5d1e46013c27e8003171340442b3857718bd13f680883d1088a34a4693857f0b0e44ec22d920109222e2427e8d468b673d7479184451a52349c7bc8f251f524d442478489022216cc89d4fa99eba3c8c7bc8f25009e3dd4240844d080e10146f98f2d22963afc7d2c0ed08ce3dee436910327113de623083ed1eea12047ae8f231a52349c7bc9351091e122424f8503095a31da7bcc3ed1eba3c8c1e884451a52349c04b8413135745dc30a84db09b244ec8c689aa9eeb3d747918f6f88be3d9e26b83d1088a052c80884911a1214446a385450e26457a7aec15f165d3d46056927890eb00ac076848310ea12649a44f4389225142386c04f119e37cc386804e9da33e9494646f98df2422c364863a9d7308a489542f3812e0202036c4610076097c036806f165603641794e7f84a20ce20e7c1cf004d381638c877c917b120c45e92fe837f1a0c0df4d4d88c241ea424c2392339)))) (q (q (ReplayFast.packedGroup 6 0xe8e0f58dae86cb2a9c6bc814b0d8d0abe02f914b00be04f49fa82a2828f2a246a48d37156618642ff868b028e0d944598871055d0d9631186210e6a159c69d90110aea34b2157d2531a6d051e69b805f03da0ed409f9410822f0a7c14e8673022e34dc02f814703da0ed4157823506c90abe1d181ec828f045c69b8ab30c3219cc354869d061e0abc0a58d3b0ec21cd434a41178ce62a240a38ab30c321a2427681168d2b1acc3a98be089db04f402f43a3827e017a08bcab315120a8414f82af022e17f42ff8d69046a0882157c29f053a230c85b8753055e0c741918b58855f0a7c14e8bbb06622d6a08bc29f0746045c5e487b91795045e1d185c115661e1c2768695022e1c3438782af06fa32dc5ef87a51821045e3c387250f5e1e6c3d48623130225fc5f18bdf11564bac76b9417022d1c3e1d184ed0d2a1c3c85d8be08e1f1e9438790bb18251a562e087871052233476b86950e1b1ed43d98bda8d2b2f7c3dc8bfc89db0a745de87b9177d0e8e02f81750f0e0a7c14e839707462eec1b884ed178a1c2417e8827107a0eac85a8bc30f662efa276c7ad177d0e8e2e0805f02ea2acc3c382d307460dc41d5883f1076233441290f71dae13b4392879b0f52188c4cb8999182222ac975941726dd13b685d8c0f0f662ffa1d1c3970b82017c0ba8a8905820afc15a82c3053e0a745ad83a317a20da434a8d691a3e113c2764695853e017c2a58bca89db0a7c4bc897b09da44121d1c2d30f0e1e6c3d48972828f19cc3c38a89053e0a746da8aab197a1a242ff85c10e1a0e5c34a83a302ea1f9c461804f028e0da46d3879b0f52188c45588eb05a623b44b9cbd3179e312495e48ed85a60dc41d5883f1076233487b8ed7132e266460888ed26dd23ae14f829d12e625d45dd8bc3178e23b416f92bd21f24dba461c29f053a230c18a8aa291870a7c14e8b5906222d6a3f3c6a90d3a04fc02786b302821d821d1c70d1a3a0e7402783a3072e2a2455586890b8219cc3c3829f053a05241b487ad0f522efc65b8bfc8d2b1c341cb829f053a1c9434a804f02920da2386ca8915561a24339870d0fce17bc3da8bd48fcf17043c3829d0fce1e1c14e87b9177e1dc45fe47e7977a2f7c3b8c2d9196d1c36339870d0ea62f843d68bda8ea71ebc3dc8bfe8e1b1c343dc829f053a2efc18e8bca8e1b0a7c14e8bbd063a2f22359c29f053a468c34ac29f053a0c5c1948bba8ce72a243458619156636e469b82bf056a0a7c14e8087010a0ef40278633073e2ef45e4831d17c1184655a8aa71af117ee0a191ea8bf311b42b1c1e900524e021d8c537072a038c3c086a709690e662029213085a18441f383e908e646321b7c37f019e206a1a9c7230d850c0616281fe84230e1413e83c283bb0e1413f83c283170de417e410187121e841e1405b80b6067c174810100b6062c03191e683b70e1c1c28060839f004c79f418b83b6016a05cd47d026648fa02dc05b06a20d4c03e408b885210dc321405b85d24f0c04582e90172016c16283bb033e068c0ee8ab88117084417480b900b60b141dd81a301160ef43c3818b033e0c0427786bf0646073c47187e706dd0bfe1bd82fe86df05d4094810514fd0c0617480b900b60b141dd819f03462bb2108c2e90172016c16283bb034602fc0cf8ade839f0c8c9e8408b8172016c17482c501160eea0acc947004d023621793a080c300ec046405b8176016c030819f214501861748695237e040202dc2e92786016c05c80610782022e0d1819f032a29ba030c05b01160e1c05d81cf00c22d440328a6480c302ec0e7869500b60184534806516e1018618f805b011602ec03081cf03ba0dbc1c3878704220e64536829701761e1c17482ad26a61acc53b8a6714f229d438481c90dc60b849e588c9104a43dc40d830102b21dc21ccc31f00b60a7404582c9077202ec03081cf03ba0dbc1c387870422018c03280bb05d20ab49a9869b0d662e641cc851b0a42153c8218b9a87334dbc47588cd16be4f2c5cb4211969e2e0c5c282e9127e2dfc15693530d362e04108877111d623349e68b5b00d22de2108c51b0a42410c5bd41cf853a022c16483b924ed0186174829d01160b241dc81010b820ba405d805b01720bac49f81ff00c201945388a750b92299a08bc8e526dd01860e78b9280b7022c1c381dd023e045c08f83b1085a020c05f83990172068c1e087b1023e0ec406e842d086e0ba4045893f00fe016c1088d6e80b7068c1e087b70f72018402d825311850ec617480b90732068c1e087b90f621edc08f808b076224fc215853d000611149a2807f03b6018c2fd8c891e36048475d442b888e18ea1d8c1dd0d2a087c0ee80b9063e1a541cc81a307821ee43d887b701160ec417480bf0e1a2b5c11282a5044606bc2ba907487630ba449f8225017e047c386844507624d14339807f00ca018c2fd8c890856158c09081ed009e4aec7c245639d7a4abc74b442b9e3a4abc77643b1884e52121ccc1dd01160e1c08f811707621a5405f82e90732144c3868ad708560f4c93b80411ade158c938853d8a7a000c09381251cd5158e2ba811f0bf206bc152822520e914f60018f1102423ada215c3b103ba022c1c3839901720f0434a831f0a7a0ba408082e9127e047c08b80bf0a261c34215806500b6018c2b1867f15dd158e175875317d2) (ReplayFast.packedGroup 6 0x119c04b886d1be2440c8374b4f95e60f445a78ef316a34aec7904b4f95f62cde0a48b3188524e9257dc26315e607c41e0839d13ed2bce04c8af290bf10dc214823d10bd2bce21488a695df0784074806a95db0f441e9840f12152bae1e983d108192b7e50092b3125d1626368858895bb25144ed832313f52b1e22f91ba8fa70aec879445d88ba1f4a55cc4d707a2123c2448980956f0094110411d804604641a5811c955f143c0608514955b032c63c80c295571cfc21f83e895530f5c8c948eb818e23ac9a94aa388c209744a84a87a2024604396903d24090a3e176828f21f929fe3c4870525bd29e60cf8d9c8ec31c5c3b04a77938a1e3c4e14a758baa0f8206bc0d7072a14c40b990c7084a154206dc0db01ae150a2b8c0cf06ea206a13cc2790ae129c631c914494df14345eb4a6d86be3e52534c1951b39299e1768283077520be4178b9094cb0b941a883ba93bf1b2c59b49cba77604a43f2882c82b704140ad4951a50a025216bc2d7278d14ee082853a80f708d403d48df9282250c0dc89508e7708dc34546a7833e418a331c73b11be20549e3465b8046030a29dc0cf02b501ee14983890f4a0ef432d871b0e321a9c877933d031e272c15d81a500f6121c4ef845f0a7610ec1e984b080f71c6c332866300f6368a4efc6350d15196e14987a5071243bc99e819f1f421dfc0c789cb0cb60e243d289992356088a4e5c71d218e2e1c3bf915709c6008c03d910e93330b941a883bc902f1b041988816932f1794206498191ae47ba336c6070cf219b24bfc4411117025c627425191163f6a117c251045d03ce2668125045a03cc27a497b91ba35324bcc56d1ae125d626d87130a2d25ce6518ca50f1e31a231bd08b0c2e4ce22b2c67925410fee37786ed07f50f9621e84d909b646341f2848f086210e489d85ab0aca00741ff462b8c5618dc21d48ed83d62a4a475d46f0189237626c84311db51cfe973873e9187401c04148ad886e00941c18865870a088a42fc7470c8121263a38241011520ce0159330904f10445044347868e08823f3c8ad0de91ebe36984968e931d043a486c28e8f1d1c3aa86c28c3f108430f41b18362095c9eb425384a63a82383c2390c1a118412e93d7043e00740128095022a1c3a349c2c5056e0812299c53326b516860e6864f0b41056e1bd90fb02b60d361a6882c8ab31af438385590d251e6e2208d528ea708a40f640f581ea190a387c60d088e10ea386c7a10efd16d638482fe8ae30bb40e881fc89f313e4284c227000513e613180130c5a3bba024c24f1cb601241148e6b044e1c2c72e44ab965605ca024c0491cc5075e1008bea8097012c2da83fe8093075c72f824f1cb6012473481eb08da21c4434911d04da142473284f91b8e090c428809701ce4bec8c180611cc239b422f81512222399c00484ab27cd13e62848e65049e396c0248e6903d611b4438911d04da09cc1b9886d220621ac3fd918103ae397c67e8d01005241fc02c800d006600c416e81c1037a206c2b3881127e611f49e78327065213e2284c24f1cb6012473481eb08da21c488e826d048621b4881886910a221ac3fd81d71cbe14246e3802920fe003410481c08a13039c97d91831cc239b422f925f1ccd075e01680491cd215c41ef884d223a093c72d81eb03ae06bc95d826d1cd6090c11c93d68093398c3868e610a1239b40248b311cd51c360248e6b088e1424736870d1092397a386c24f1cb600b438693eb1b8d14260248e6b049e396c28481e90d2a371a284c5091b8e1c360248e6b0d2b111c11c82f28a1300a4731850915223982284ce63049e396c01480491cd6111c54e8e5f24a621ac43890ed223a0f7c1368567048608e430681c511e2190c1c6869524e101261278e5b0092397c95d8e628093093c72d80491cc20e646e3802903d22a447314399812e1422024c405209a159c0248dc725e2398c62f8e6c809310148269351088201241278e5b159a3e642e88dc0809310141e88d0319fe23741cc921308b2012421d8473239a4632281c48f0a051b1e17887b716511ace4198b1c8d530e4498d469d8d9a1462072c0e526451a561a790668ce711f468b43dd8bfe217a1dac507092d0abe28284968543093c0424117822e0abc042429f8b2a0f7210dc56f1805045e0428aaf0d521a74150829f053a47cc4e5823123c232f410d827d13be18b43b083b5009d02165448085044a34dc5598d49255e2ab46964085810a1aa434e829f053a350c69b805f022e426c2a081450332050c6938761076b08b460a4117802634b2053c695014e34dc02f86731a86045c112822d03da050c5449147076a1a2a34ac117044a021408b8229197919ce5438116814f272c08b822505420a7c65e80a7045a013c10d828127ed029e112805f014e2b1c053909a8bbb011c22d942e8747116c02382c1a692176c2014117849e045a157c0a7158d051e3c489fc822f2a2408b82c1055e051a160c5dd22690abe16082b50be607fa0a3c147159a34dc5448db5022e1aa415f82b5055e184401d9409224634741d185f10d061dfc6dc83c3074a27f44d289f909db18cc3c489fa874736446d783658b32281a157c2c1056a07f20a3c11705820ad443281fc822f051c08b82af03d233941b283a3057e0ad43088d6300761a0c68e83c3224636e41d2855513e1)) (q (ReplayFast.packedGroup 6 0x4bc2e2827b0b751bb600f842f0122063c04a412f84b22d440e9808707a23cf411f86f90cca1bec7768935073e3e1409789c504ce1bb2097c25916a21be433283d103a6021c79e86fb025e3bb249ac9fb025f074c11f843707a20094011821d044608dc5c390c71f0a04bc3988fd88df708fc1d2890916b627aa37cc25916a2075413d808c8ddb08dc4db425983a6021c1e88f3d1b06361411f8259169e260c37d839f0d9621247c2425984b2262c0d288fc8b7710dc012823704390c0e1c1822284b3074c04383d11e7a08fc77683a513060f041e181dd060507561eb83d303aa265412c83d30dda074c1e88d831b0a08fc50f90cf109109661eb83d30b760b1415c859503a6021c1e88f3d047e3e141de82588ddb16540e9808707a23cf46c18d85047e1d1c3768f8504b30e7c4fa41d3810e0f5c1e985c104b21be449a81d30c6618bc5c08a39148e172450381d513092e061eb83d3148a28f44da81d5036e266a523c6f903a618cc12c85c1010e0f5c1e98a390b92291c5c085b78cbe16da5c0c429131e08040338080948f029c11f8a470f1a27d4376898f170202343464b8185da09ea376c3d707a61bb42dd874714930ae48524a4787ae0f4c52481d5133d27d61eb83d313ea07544c14a398c5e029c11f83d707a628e437685b70b76197c3a382b9058a29041de878d13e5074e49a86f904b21704043823f07ae0f441e98a4703c22e042db85bb0cc2197c5c18b5f0822074c2e48a3f0f1229020e9c2c5057208fc1e88025003e294c52a878b13f228cc1e181a503a52e0e21b802507a617041eb82590df224d45238b810b6e1984318821c97030f441e98a450b9228e44cb8a06948f24d437c82590b82021c11f8a1f148a08f4523898f0f120bb45248a2b21fa069448c4a1f87ae0f4c2db83d707a6075432f899b133a1e244cf49358b820f5c1e989350b760ae486e4a13933a1e2c4cf49d1947e06e44ce49358b8222fc37c825913a224d431990c3135a06d44c749358b82096411f8a47126a29243c590a113e924d612c85c107aa0f4c515908f0c2e24d450984b9143e2dee29684ac9487068c06146f98b8209641eb83d3148616ec15c896516f5096612c85c1086e10a437c825916f72dec5264b7f85ea25925bdc6f3047d19f637587110d85171619a88190119096604385c10b8a080412c867d0466019c48b85c312412dc621b842f051e0bb40ee8676846708cc502467da13a171612c85c107a20f4c2e242598b820964588867d04b2170458883d707a2008c1e9858f0db21b5c5b88b6b08222de603280c696e308fc379899a96d7171c5054b5b87a20f4c033841084b3021c5ad85c107a20f5c2c786d70db218c421b80250046087412c9065018d2d7e5058a0d0f12283a5adc5c116a3021c3464a7794ee26ea5a7c685133919f633e88fc96230f5c1e886cb0b1d021e043802525860a0492145c58b8a103450245c587a20f4c2e2840d130908ce2e18a0a810f021c1198d6692cb10dc21490e10df61b2c31d423d847a291a42fc1b513911a164c1878f133508f6522878f13e9045e4f58a0b0f1e2832043c23f0d0a045c11e808710bd08f621b8429047a190437486eb12ca2944526878d13ed25961a18964822f1a1411f8437086a0f442178117057a0b2437486eb192e363c5288a4d0ece1e346c08a3113ee44e40c983be95f70a1c48f4af38372274a569ca4f149a1e3c4fb41178d0a10dc2148117284923160cd8a34822f0f44131811711892ade528878d1499045e08b8b10918b23144b2c437004a08cc11048c58d0a10a41ea871721ca492a3aeca510f16293a356c025003e008c48a411d886a047233ec5c7124118a621a842f2566150a1b2c4ad12c908fe462823f165e10a40408231085201fc040862915e63c340818a8b12120e74996423f8c522bcc786823f25862b4c55b86ad020508fe1e986291ff20f5c1e88afb014a08fc342867d205610442db8365206108fe3148afb047e1c2c6dc8dbb086e10a41eb8025085e18fc32086d119ce45d43ae4afb8472040c3148af31e1a1c2c0f883c1073a2d3a55bc429010201fc9618a8a869f0d3c11048c58c520f447ea46ad8d5a07c2314c6290206231404d92c2955f06dc4c248c58c5223140814907886e2ada462c429003e10bc04d8091010201fc13a820b0476242448281f1062e248c0a5875e8c532bcc1e886291de62d445798629118a1a546f848c595e60f4c3148f0108960f449848ef28c532bec1318af30c52231438581f107820e744848b4f03e22bcc21a842907a2008c319807713f62514090812706623a6c7ef89c7271a04645579353017e241c4fc892d166f12ec4f748c5966e23125acc151106923161318afb0d16191c34788c503e118a63148a84959710a4040835700fd23161318af3061e0e741e089eb21b217cc2ed85ef13e6260c4fa89f915962312314d2710c52112c57d846710d2214457982630e160f040f8839d13d6242421b842900ee26945ac89fb0c860cbc2b385e5138e4cc445f80bb000227e449684bb07e52d664848077086e009409894628c532bcc57d870b00be10d4214842f07a636945ac86290296145c23e802d28092d661e98af304c60f040f8839d1212400c093894500ee2d3e11389a495f72d3c5ac870b15f52d6657983d11de60f4c780844b123e) (q (ReplayFast.packedGroup 6 0x1794318807106ce02ec1b546bd87a2343c4244557874a0f44687839f1da61d744af85eb0bc621221cdc309025e09ac0ea823f07361d744af85eb0bde155a2bcca350f1628da2abca0d0f16283a1cdc30903aa0e5c11f843708520e6c31d84ed95a617a4504439b83aa0c24097867909da178c04585ef047e0e7c043839b0fd628d21cdc309025e075433c84ed0bc6176411f839b073e09a40e9861912da26fc5158a291f421af42ab871d0af227849e4889292db0754184812f0cf213b42f1808b0bde08fc1cf80870fd707841e8801f12da01bc3f5496d83c20f4400f81a100e21fae11b839289db08fc1d2839f04d20e5c1eb83d314ee41247d093b9047a1c0c38e851b039613b440c878f128214b449089e512d6288c0cd80d302b6255a276ca531246279c51a819b032206844ad896d0fd624ea184c23f025e09a40ea8397010e0c242768a7706262b4a362c819146913b684788bf0c2e008c06343138cca1a32184c23f025e09ac0ea802312be17ac45f8617211e031a0eac12f010e08fc1e881d506120a7436a84ed0d8a1b0c3888717131e09ac791831313ca1e344f4498f92be26d43198a4c92bf1e344af89b88d8b34c41cf8d5089db10dc012835f24c50c260978087047e0f4418484ed0d8a1ebc3a38d2d074a343a3d7cd31074a344a362c1e10f5d13b61e884ed0e8e34c40f48cdc861304bc0f08087047e0f4418486c507263c8c1d28ed30f5f03e400f80a300d51b160ea8087047e10dc21483d707a210bc44b839f1a6248ec2e2c3d107aa1ebc1ea802307a6031c0649347032e28cc50884b7143513b669681e919b10e4e79181e91c0d0c26696839f1a9d04be276812f03ab1b24374843708520f5c1e883d5085e008c834924921fe0ad491d8497018d04be0ea84ed061204bc0e98619086e10a41eb83d107aa0f4c4c7899f217241241c9863f0bee4a341058a6d0b8a28c42968a21096e0abc50a45c5947a29144f289d50aae0b4c18886c50b89267e11f812f03aa263c4d6899f133617cc505499f8f1a267c2f98a0e935b10dc214863f12be29324c7c1d509da08fc3178ab709da18e40978581086e0f5c01283d5130f430411041d583aa04bc4c189f712fb17cc4f549658c6627da462c2f520d10abe36982ae89db0754097823f09da231456985f3022d17ae52a878b14a513b60ea812f047e2d3c4ca85ef13090c260ea812f09da260c21b8025043a088c2dd83090c662652184c23f14262e1c4ca867906111786374843708520f5c2178717247650e2276c12f086e0f5c012842f260e088c2dd84ed0dd217c42f588c5247a1c5ca1c44ed8b7610dc0128223043a0754097823f0bc213b45c383090cf227da276c9f913fa13b44fb45e1825e10dc012821d047e17844af8a55149a1e2c3198a5292bf1e3c3c68a570c6629422f0c5bb086e0094111842f170e0c2433c86710bc228224a0c23f10321e3c3c5933714a9238611f89fb13f21e244fe933713e1231621b84290be217ac31d48ad912e3c8c1d28ed2912f0e7c1d08ec083ab021c21b802503aa0bb4181812f03aa225c11b8437085219042f3808a912f07541768087086e009445683bd06860d6411041d583aa2654319862f12e226341aa81bb12ed1bee5598d78866b01ac20741d5825e021c11f899d132a19e40ea899b0f12267c4c583890efe1e0c99b87030e3a146c296895f12fa2624069833505de12ec4944335871243f41de8175033a0c3c0ad894083ab04bc0438995133a074c30c8437085217642f182f1131e190c4c685570d7a15e444b88e10df20bc41878357067e25044be87090e7a13bc5948986825f04bc0ea86fb118a0e5c19a48c5847e2b4c5bf89948df7075409781d3010e0f4479e8d831b0a08fc3a38f85073e0cd64ca82ed13ed07560e9808707a23cf46c18d85047e0cd40ea87470c663e144e2839f1349075619a81d501162c4411f81d3010e0f4479e812f0df6022c1eb83d5169e0b9c46289f9138e26943c4832f13fa27c47c28367218e430429686d712c9268625b89ec918b0f441d2839f0f1e20647768f8506da1f2e0cd89208df70f444ce89fb05ce0e941cf8eed1f0a248c462836c83ab0cd409782d103aa074c04383d11e7a186411f86310df60bd4173823d0f96294c4fd8a3f13ae1aec1cf85570b891f2e09783350c621bec17a823f0f9627c440cc78f14651f2e11f8335025e18c437d82f505ce074c04383d11e7a20643e5489992721e3c496481987ae0f441ea839f0e6227e44e38fd90f120cc418e89fd128a276c28386dd21811f2e0e983d1046e3e1237dc12f05a207540e9808707a23cf430c823f131e2d3c4c1899d131a22fc1cf85570d7a25dc2e2c57911321f2c1534335825e08fc17882ed13360cd44ce8789133e171403d88fc8b8b04bc17682f1133608fc19a899d0f12267c172897703a60f440458971065e4fec7c28fa10b750cd631989c512e104be0ea81d3010e0f4479e8d831b0a08fc09787471f0a0e7c37d8633138a25c44d289ad0b8a0cd440c8fe91342193c4dc49c583a60f446c18d850e8e3e1404382271e791bee11f81d3010e0f4479e8d831b0a1d1c7c2839f0df627da4b2c9ed126b12dc4f746fb810e1be621b80250607028418183bc825f08fc21b8429025e25943208ad3115a021c12cc237077904be0ea825916a2) (ReplayFast.packedGroup 6 0x1c42ec83d1112a18e42dd861d0b8a263231cc0710bb225c492485c486c708fc3c78725010210dc0128ad30bc217aa17bc43705ee0d441a7c0710ebe0d8c012834e85ef0bdc1a8823f14a61e3452b808115a610dc01285b70bc3178410e46338db216422f0c437004a3e8438e82208123007c217808f0122199499b45b780ee248a2abca3515a60d742ab85b70336248a2abc3a50742155c1db45b787a23b4c44b85578516248a17bc5570b6e178417b90dd141a17bc52745e187a20f542f085f78d9a125a2f0c02311d517661eb83d10bb116de1a8807107ae0f442dd85b70bb31b2c2c845bb886e00941a393528b6f155c51f89b70376275a2abc35100e210dc012875f0d921d6438b8363044114ee1e88895037626ca1a8c53b12860d4492489568a77008c15280c306a2255c84785190d9625542f888de86a30d44040894500e208fc3c7878d12b6253c4ae92ed0da6252425e89270aaa253c0d088f886a302044a2823f003e10bc0e9835112ae1e344a7895d12aa42e482b809486a3253c040894503a63b8c4938505129210d421483d507a64d0415d84b10972252a0e9c23f086a10a4011895b0a2e1e3c4ab869d2195050625c8a20810f29345288789149d020604381d3010201c411f83d10ebe2a645274087810e0504040891f03a6021c011819f018649a417282ac83a7021c040835103a6021a1a8c35106ae09fe01180c3034628c2043c437004a09fc10e8081010e09f448f427f810e020457d412d804a4562043c0230782021c5458351067e04b48a183c2825b10dc0128864810f10dc012808707860e1410e408787820b941778437004a008c9888220810310dc2148025010e020414983c11186021c0408293046a0f02050c6650d150236144827e810310a4565808105120f02043c08700e204b417885d903a60a2429d8acb220e0284046868a8a77021c09681d3051217641788071086e10bc03d868b0cee08d4050412d825a074a1b5c43727b1074e21481d2825b04b4011836b0332067c1aa80c286d701c41b5812d23721d7a096c36b051201c411f843708520094345853b060601ec332807f025a2e2a29dc429034a067403f436b851205d403883d1112a08fc1a88357067e0d64345836b034a064c49088f91246241448188fb0e5a0b64082881686d70cfc1ac8437004a0c0c1a1c66504450c4e06182ef21f904be29890c6810f021c0978309851210dc012827f84fe0872108c3d707a616da097c0710d1e021e48f807107a20f4c043812f267a0844051882684230a1c347412f886e00949a68087085243bc041408b847e10dc012821d04420844332834305e20c0a043cb31086e00948204071810e01c4189838501161a9c097836b07860b9432d834106110dae0cc949a825f021c0388313070a022c3538023014243bc17280c28117022c09781e106d50c4e038808706261bb4038436b87a2007c1e9941928510c4e2dd83c0861310dc012823704410c0e5198a370f1228d212cc33d0441051e4b3894f13c214ec498408b8606160404585e50c6209640a3823f086e0f5c01283d50aad0c0e12c836a84cb44f44674259811601c409786330c5e0d542e241478116029c21b80250dd2051c31987470bc208820a3c08b00e2277c37480a7010e10dc21480230c86051c36186cd0d9e096454580c884b3022c03885ef04b206945014259811617bc4854147811601c44ef84370852190c043823705e210dc21a9107159e0ef2045c4370852022c31d85810c8201c404383d504ca0c240a390e5059209620a3ca3106060f0415681a3028d0c2630c83d10df50c0e21b84290c820cfc1ab8351146210d401187230712290c1e14265886e10a43208071010e008c17782e5028e0d5c06141479462008c87880c28117022c0a341d381060664040414780e20d5409789b3036a274a045c071010e10dc012835901160bc4181408b810e01c41ac8a49025e078431c83d7085e0f4c2fb808b0b7e2cfc1c2899913a606e451d408b825e078431c91c500e20d64043843708520f5c217802307121c444cc83bd056a0bbc91d91d9018d01c635e82370d7a0c24038812f03a6021c11f83d1134a09944dd89f7014e051c6c28747011627ec58889f90f120c4c4fe4147934a27dc21b80250442051c0db89f28d7b10a411c80710d7a27dc11f8437004a08840a386431d3e518a0a3c3d707aa178c317858113f227ec86081468d7b01c41848239134a074c1e882271f090e6e1eb83d30cc2411a184c30906d60c24038812f073625944f981b7134917164d181b5036e273a1cdc3d1010e34b46988747078210bc21483d7086e48ec37c82f105ca1712184c3d1010e34c469681d31e7a10dc01283d521ca0c2431c917486130f4404381d31e7a1604038823f086e0f5c01283d503aa0c241cd85e30c62155e4c38b5e873708fc03881d3010e0f4479e81d514120c261e8808703a63cf41ea8581047e10dc21483d70bd217943208a4d149e1e245288389218226644f189d3063a090479141d593d60c242f48ad280e3074c043823f07a20e5c0ea80711e7a0e6c276c30909d90e6e0ea836b8472022a184c5e50bc6045a038c1d5072e04bc0f08087047e0f5c1e883d5003e0e7c1d2826b06120e6c76987af0aae1af42c090c103d237841b58ad30bd21464038436b803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7406b418b87a20f5428385f682bb0f5c1e98a071026261206bc23f0f1e0e5c4ab8ad303aa035c4f2871d1f4205744da80771241057621b802527a5035e06b823f072e1e3c3848317050222640ae82d3017627520aec23f04921b1414b82f9072e07541a1896b06ea2b4c0c593b90a5a288c06981c7136a09dc17e8829103a05741d2873b076d071e21b8025044a08820c5c24912d60dd41cb83d707a629dc4908077136a099c0c5882b100e091c0e381cd0b7e08f2124c96b06ea07541cb8ad30c8e197c332823d14ee07344908077136a099c0c584fd04910a0618b8709052e0e5c11f878f0d8a07541a180d712d60dd456982dd02f6033c140881d069b057432f8665047a073453b415d838e08fc1eb83d30b7e08f40e68a772772146c0ae834d05f90d0e11f8ad307ae0f4c37286e7047a288c32f85bf0a5a0b143c14281847e1e3c06b896b062e0dd441490ba81af08fc0ea86c5072e2b4c1ca89410a62320c332823d14ee0e54298823f0f1e04bc4f289410cca310c1e983b11906326c511818901ae08fc3c781cd062e0a5c49c82dd01a20d8a0bcc23f0f1e0e5c011811f065a0d9c56986c503aa09ec0bc80c3127249a4062828102fa27941b8835112d60e542988c8306850d461e883d5020a272c275849682f3047c11f83670d8a075413d832d0f1e0f4c1a7896b02f20da41ba80bf271627541a88a2305a64f1c4f280d31022431c3f4851b02b90da60bc832d023e008c0648a17050213bc4f28371020a272a1b3c11f00460d9c34e924901910d9e08f802321950d0e11e83430dca047c11f86c503aa09ec1cb8ad3065a1e3c1eb83d509d6124c86089e5052e0dc41a880bf12720b740be89cb020a25ac4a08d610cca288c53b80d1039a0d8e40e882921790d46196811f0046275406182d3278e204441285b512d60d3e1ca818d16590d0e372823f03aa1b141cb8ad30f1e0f441ea849721261b6c6438fa113aa288c53b829505a64f1c1b981cd1022206c069896b036f0e5482f414589722802038c1b700e2051408f802301921a7406141b7a49201c2040c36313e101c60a2811f010208fc21b8025036e2b4c1a789f913f61e244fe89f104f601c438e8fa1068e0872038c145023e02041a7823f036e27ec4fc89f10f1227f413d807107a22b4c44a872d0e4e1cbc21b802506a225841a188e086a3276c08f843508520f4408282ff1d023a4c41683690a2e1f940948177017e24b21a7c071047e02040db8ad3028a047c21b8429004a1b140ea827b010601fc145868b0cca088c1a3c235170d0a061eb83d5170e0aac860427b886a008c08d812f023107562f5878f0f1a295a0dbc34700e20a040a28081047e06dc0ea875e836f1b54011811f086e009413d89f10a0a03140db91f686930684484427b853a1b5433e8023023e0d8c28280c505d209ea1a3c145023e020411f802301921b4c1a3850513e20d8c51886eb0e22029c3614347828a047c01180c9050b1b4c1e883d5092d0a0636a871706921d6a13dc2ad03ab10dc01281b786be08820a2c1b706a205140ea814d26a507560a281d5036e0d440408071047e10dc012827b0f1e1e341408ad30aae178452b4281847e142c1b0828484f705140ea81b706a201c411f828104f6142c142c6d521ae0d8a140c437004a0d1a13dc23f07a2020456981d50d8a0d4421b80251242066c03b88ad050208720a2c1d506a20204038823f07a209ec1a7828515a61b1444a814514a617ac30e89b500ee02420a2c34f04f6159c1428351036e08fc0ea86c50a0e1b740408ad307ae0f543c7878d13ae295c86081450b6e0d9a0a2c3d1037206ec4ce8145136d0a161a78351036e142c28685ba828b0a140a288ac8b77284451984bd096e24c49598a1a86c728dc3c68a32869f06dc1a8834f0a161b241b185bb21ea262a2ddc8c513290d8e1a78351036e142c276827a869f0d3c50682f7149d0d3e13d834f06c62bca276c1b913990d8e03883d1112a09ec30e835106bb0bdc4d3807712150d3e2dd909d05ee261213dc1b706a201c413d83d707a2142c3298a2884f7075411f827b147e1e3c51d8a3d0697281417bc3d107a617bc206427b847e0f4403883c5010213b20eac08100e208fc1eb83d104f616441e286d103a909ee0db8351010227cc13d89fb0a1627c213dc07107a20bdc44a80810c3a26941a8808100ee24220dbc35104f610dc04081b7069e27ea0dbc08100e208fc1e881b7078a27cc128872d112a27da0dbc3d1047e01c454c808106ba17644f98363130606e40db834a86c717d44f5435d87a208fc0388a990e4a0204569897d010208fc03883d10e4a2b4c44a868506ba07544f9435d8c3a06e41a5c9a506ba271a1a3c35d068d0bde04089f684f70d441e8823f00e20bdc54c836306ba0d2c13d836307a208fc038878f0e4a0204569865b217e0a2c490465b847e01c41e8878f10320e943e592cc84f701c42ec827b0c7328ec4e981b90b77265484c8a088a770f541e98b7a84f701c42ec823f07a22254396827b0a7609442f789c90372261229dc98d0a7617bc502453b80e20f4400f90d51fb2423c0f7806b1c3909ee21b828505ea17c40ff827b276d0d8e0388437004a0d8c31c82f50a7617c413d821c8a7717644d98a3b0b76187429d89d28c7301c42ec8639132a26cc0db8a3a8c73) (ReplayFast.packedGroup 6 0x25840678177125a02fc4d040cd81ae0f541eb805b13fa028486089db052e021c92489f90d6a08fc4f8808d15ba1bac14e86c30e0609ec3708ad300e204644b088e1072a0d3c32386650cbe05cc4968a77047a03341718379039a208c2a8824b11c613ac131873d0c32004a08cc3d507ae016c06b89fd01424304043924913f227c40468945086a10a40a880cf02ee24b405f85170aa103461ea83d700b6035c4fe80a1218249244fc89f1011a25141e9852d0762410c4b080cf02ee24b2050c0d7010e49244f8808d086a10a436d83ae811b035c02d89fd018227b44fc853b1269021e06b808713e2021c06b808d02f2016c4fe853b13de0d244f684b91259021e0468087033a05e401181a30189021e02d8087071228da043c119011a0bc41de8129010e023419f811900b610dc0128223046e1c040508a0e810f023408c824900b610dc012822101a2021c4dc89d903762902094c119011a0bc41de8437004a04a41108341086e009412c827e8253046404682f1077a0d5c4cc827e8233016c1848a51075a0234178811916921c3208cc437025a09d4401805b061229441d9808d086a0f44012801f085e008c1e98b87218e0e3c0b0908922b204641438283032a01ac50485df082102360a38129031e023402d815b0d59063e14981a5146104a60a380d7003e27c409488e1032244ca094c0d7011a27c40c7892d0252016c06b89fd218e14b459b418f811a035c4f8805b13fa051c0ba8437004a06340cb827b019e2e1c117838e828f023402d80d7028e27f44f8818f218e14b44f784bb069224b20c7c0d7028e27c40c781911211063e06b8147011a27c4094c175019e066c48440cf81ae25844ed8709128a2b7417f8105105220b440a87e5025213bc4f680cf125a02fc4e382d9278d033e1bd829700b6035c4fe823f15a6033c1a68c1c828f08fc046817500b610d4012801f0046071c08f815b060628c448a838900f6063c35389a912ce046449883330282278414b870906f616d40a388290a3630742438c830cca28ac0e689be82b7071c08f8175086a008c0c981a50346046448f88fb124a23dc0ad81411209056e0678389123e0a5c384832306f60bfc0ad88290a3630742438c830cca24640e68900838f071c0ce81a511f1071e012801f0046253c0cc89148283021c5c340d187060b9419e83bc811b035c4fc81c71465021e21b80250e3a0cfc7d0821c80b7035c11f876502820c0c043805b0f1227e404680d1038f069449040d1847e1e240e380d10706008c1e083c30682450a068c23f0f12275438286e3086e10d4012802313ca0df40e383c1120e0d5c4ab811b01a2266c17681dd044503463e9831d0d820b540e589c3039203441e1838712d6074e17f93bd1051034614a82b705de24e49e3881106de034440d41cb85aa0c7414a83850736077452282ef039624e49e38811104a206c17f80d181a225ac511852f02e502360a080d7047e016c3c489f90eca021c1818437004a0b9404681dd01b6088a0e3c2931241036e1728383067a0efa046c2e5047e1e2421b802502ea064c0d1819d12d624e44ab80cf01b627941c1833d011a0ef206dc70507aa0f4c191815b0a3614842568a2280b708fc0a087650606035c4fd8a53038e074c50c805b097a24ea02dc435085e068c02d80db0aa5074e0a080d713f608fc3b2808703a60a4c49141d38eca08fc0a08087014e035c4fd81c70db6075418182e503a60f0a0eac437086a0b241c1835283a7069449141c7828208fc3b28087038e074c2f98b5e83a708fc0a0876503a5071e0a0823f0eca071c0e9caeb16bd071e4ce89d7038e06e451f41c7828208fc3b280870bca2d7a0dbc2c505720a4c0dac1a50785050692481411462045c59a8638828309241a581170e0205020bdca0302f227fa0a0c117214217c44c292490372272208bc0d713ee0bdc4f540d7847e035c3b2878b03aa1d7417b8a0c81af035c52b823f02821b141cb8a5302f628fc08b853b144a2b4c1e883d3097612dc206893b143217cc05f8b4f031706e44eb417b847e0e5c0a08117028208fc1cb8ad307a20f4c4cb414181ae050450685e915d5050606b8141149d05e6011869d1652062c884414181ae05042f78a0c8283035c45f8a0d213227444eb412f8bde185a06bc23f02f2035c09781410af228c47d0869721ea06d20a0c12f02f2035c0e9814102f60bdc1cd8a0f0a763e8434b87030e3a146487a898513fe28144978a0113ba281c16d81cb0d7e0344373846f052e0dc49a5417b8282091c51d4141847e1b2c28c82490eba285449b853b028104be0bc80d7047e05ec0e381d304ce04bc3ae82f7141d04be21b842f07a614ec0979337036e1c0c1408277219e09243384281885e2bac17b85df27c909de3238a09130a27fc5028a0113ba197c35f846f052e1b7c5034267a132283c0db869721ea28220bdc17901ae05ec0e3ca31213a06d60e381b5049228a20e3ca310bde280a0dac98b117e13b20bdc17901ae05ec84e817901ae05ec0e3824905ee2abc4c681b52492273a0e9c3d107aa1b340c581d3092d09262f18b1082f7035c11f83d707aa1d744e089690a760dcc51086e7048e28ec87186cb132a146486082db039209a449b89e302f60a5c18b8571074d091e5049099132a492457941c782f2035c17b894702f2)) (q (ReplayFast.packedGroup 6 0x8120eac07b00de0f441e981d5040b019420741d580461bac388815b018d072e828804e836b0b2415f8748825b0afc096419b85da0c045334191886a10bc0c8853882f701bc0da80d682b70f5c1ea823c80c7018c9cf40d183364f0205ec0bd00dd033e13e80ce817b09f4068806e80f7280c504807b130a05740ea8a0b017a1e1c3dc87ad0f4627ac5068a0f0e0a072c2f38159828a056c0ac89bc817b01ec4c281d51416029c11f803d141a02f44f5878d141e19f4369817a83ab1ecc84e4145807a1e1c35a83d707a20f5447488a9028a27fc36b8497215613ac30c873682b301bc1ea83d302b24e620e5c2df007a1e1c378806f07aa0f4c502823303aa232444d90f70b424e644de81598a3612b40448a010a42258a05ec7ad07ae0f4c409806f052206941e0855516e21d5c345407b80de01ec505815904c6072c1028a0d0f5a08fc10e89eb034a0f041ac80bc843b1e341348a0f217226f2102c07b141628141ea83d3007a1e1c3dc87a3279a27ac50788c904d2226c87b89bd27320e6c28d8a07095a168c99341cb840a283401e86b50f0e1ee43d189eb141e09a4135870506ee26f44d3839b0c62281c0e585c713924f2c194863d1192517c87b85ff0edd056603d8a0b05c2009400f8023043a0814506803d0f721e8c4f58a0f048e05640bd824987a20f5436b83b4848f0ddc382803d0f0e1ad41eb83d1065a0ea441f883d119a22a437a8a7f0e7217044ff8619215508163688204843b01ec5058a05043a091c0a38a0c848f0b84012801f004600f43c387b90f464f344f58a0f11a606e41bb884113920ea4060832d02b1087603d8a0b02f727fc0a2c4b7097a2b7a03dc3d507a61ecc0bd803d141a3b8c834892f057612c40a2406f923e01ec037821d121501be03786ac843b247c1e883d3081a007c20793b32566087211ec29d0daa1ac20bbc191050a05da117c76104410876490890d096e243a102c3d707a218bc2c84203845613e20eac6b70b861bd20e9c2bd05920eea037c06f028f0f441ea82ae81771b4c33e407b85ee242a037c07b028e007c576806f123e02ec3d981d30bde0bac4c584ed145102ee05d8920817f0f441e98683081902ee3568147003e2bb403592b300f601bc48f83d107a61ee44cb840d0b820754484807b12460b840a3801f15da01ac48f890f122e02fc0dc88f90176240a05fc32d0f0e1ad437a88cb11521e8c4928a7f0976243447b8771017e240a0efc2351c0d07761e883d50db6125a0eac14711f9068e0d1906283a71b2c00f806f00d617a45a141cd93660cbc4e9414186e2475c0a041cb87ae0f443194101820228820e4ca3d126612ec50e4147828e247a0e3c329278d06ee50584bb140106de15d82cb0409069e5088931097a28ca0bbca1b02ee28420cac7b50f4a064e0c88179926205e450d4191886a0f5421783d3095a12c4071853e831f0f541e980e3096905e625d8a3282ef12e44984147828e2fb20b0c233140d056e32792f6828f17cc48541418e120dc418b82fc81af035c01e89fa80b700f402d8a56825b0e240ea404584ae0112094c2ef040504761958c4482331144a2b41178f7206da082c43f2339036e23b853280971164025403d8e4a00f2069c4471a09033607d81a6817b1ee43ef4091887a3422046c6e91101022e22a84d0810f0f2c3b4407b924600f6046803d146201ec14986ac80f701ec11f80bd007a28c4181808d010e10dc01283c10122022c1c78220812300f4356407b811a08fc05e803d06060e24518808700460a245458999062500f6069808d010e01ec17781dd019a0f4c60d801f004a0f4420685db03be103c032855307aa4d1c053805b124a1bac1c48531007a0b3a03dc0d3011a021c02d802300f604641e0809101b64c42048c05b010e023408b807b127a034c08c890707820544545833f023a257408289e880f7045c0a880cd01a60234043812907820244545807b067e047447b8905020a23e2048c08d01a602441b54129851e0f4400f83d30281045e06680d3011a021c1e8801f07a6045c094828f025a05061498334825b09ec1e08091068221d2094c117010e016c4b7816d0aa5045e06980bd011a021c02d811714aa24f44b7838702321f4c0b9852f0976289a08cc2931249045e069808d0282024443a410582ee041402440d3819a0f441e9840f01a624dc0668065123d034e069805b14a214eca264101897624da069c0bd1499034621b8025019f0a1c10e40cd941202f40468087047e03341478b5e819b023404380cd130a242c149807b21fa269c172885e812310dc0128fa10e3a088403d8090819b02f45af823e817b0234043805b05e202f417b8a0f21fa0a4c48540bd811a0bc4043805b017a0efc1c48a50817b0234178808700b610dc01286fd0d2e29441c48101045e1c32050c5c5131a25dc0dd8970811b045c06b808713e2154c06b89f913e202344e382d9052a016c4fe852d0a6227bc4b080bd13b61c2418e80a1097624b205ec0d301ae27e4370823f15a6016c4fe83d707aa1c74860838f1f42191c32f8a77047a0dfc0e682b311424bd425b89f30dae27b2050c0d700b627f44fc89f10a5a27bc29880a1017a2682050c0d712c227e404689c705b21b040e98944811b016c06b89fd07ae0f5492489f913e202344a280a1218203444f780cd0a62) (q (ReplayFast.packedGroup 6 0x2aa05fc0990bf502f639a80f2816f1cb405b847d017a188c20d842108d2227c27840bd916222cc8418871083213c205bd3f30ace02dc23640bb846a07b2050c0131e7502060769055234d01ee00f8ac30e3e1e02038cc7d090e3172037c1eb1ca9016e02392d708b6090c14f8402807b07a40f78f68804b0b4c0e3401f87a2007c1e9840f012e01ba011c22d0ea5007e504802300e2009450483d707a600f4409801f0b82058402d862f0175016e01e8a0903c2007c2e083d707a6204c0b08a0b0102283c0ae802300e21e1c506870514061ee40ac89ea807b00f400f85c11412008c038878707a626145058b6b0b92281c502839b04220f844de8a0f0c8e19ec1c080bb141a1c140a292d4807b28240118071004b1ecc501401f807a028402d801f00460f441ea83d3095a009403d83d507a612b45008a09004601c41e886870cfe22e42338869017a127c79a40259412008c0388a030f5a1ecc3d18024817b008c1e88a0900e21a0c44a88f50f0e0f1c50187ad0f661e8c3dc8a0d1416283c4f586b50a3a0ddc1ce93192639016e01e802307a2016a050c03d003e13ac0ba854f140500963dc802300e21e1c01240819412008c0408070807b28240118071007a02063d18a02807b146c504802300e21e1c0c887ad0f661ee4012ca0f141a282c4f586b50079007e00f8025004601c42a48a0280b73f341ea83d3095a016a03dc5a31f89016e01183d107a6168c7df4025803e2824011807100de009424c8a030f6606840dd892e804b0f4c1ea8650803f008c1e883d31dca3bb400f80251dd6063c2d14025803e008c1e88a0900e23b9c34188950cfe3bc41e38a030a8a11b4774886905f605b4024401f80460f4450480710d06225433f8ef10bfe0f4c77284531dce1a1c7608435003e10bc04a824300b64404012807b0a7e1d942b5407b87a2008c1e98ee508a634446868a0900e21e1c21a842f0f661e8c3dc854508da150c3148ee910d212644f591ed10a20fc44b18a0b125e0b7c63f859f0ae220ea012c3c71412008c03883d10cfe3bc47738683112a17fc47a83d31dca114c02d885d085e007c04a8243004a15aa02dca0907a2008c038867f1de23b9c1e98ee508a6458a012c3d100463bac1ea83d30a3a147c1b24023810210a421b8025004618ec55a402387a20f4c03d8023081900f616f86f511ca4e62011c0810046035c343868300250096012803d0bca01ea01ec025007a0284040802301ae01ec3e18a4d046614ec080403d804a020401180d701421ef2012c3d107a6103403d40238046034401e807b00b608cc0ca40238102016c03d80bd004602fc0ea8437010202f402d80d1007a033c3dd838900de0094123934d004a091c0378199086e401c03783d314f204bc8748178819f016c05e808100de10dc21a842907a200941ea86cd05e204b424b8515029a066406783ba81a3020402d8a34817f10d421480c10a2a077202dc0bd01020f541e986c700f608cc06881dd017e294c49d84bb144a14ec256854500b502fe05e86c700f602041e883d300de10342078067017e293405e807b07aa0f4c06881dd007a1514256808107a201bc206840f00ce02fc119810081a3020403d83d107a601bc206840f00ce02fc4e98081017a1b1c03d83d107a601bc206840f00ce02fc0688147022e0a1c0e64147949a00f43c383d107a610342e08770822f020405e86c700f60f441e9806f081e019c0688233034a0c3c198832f025e43a408b806f12ae01dc4da4117828e12ec49381171251051e4c4894b022f06e412481c881a30f441e9806f081a103c0338a4f017f01bc0d282930f72045c2f287d3007a016c51f831f0316267205ec081017e0e2406880bd028e1e9c0d1853b007a289452984bb1275051e06881a7017a02fc1c4806f086e0094011819f14f2051c0ad82590191056e037819f017a10dc05f838914f2051c0129006828f008c53283570191034605f808100de10dc01280cf0f4200f4178838902f628d205fc0bf00f601bc0d280bd0466051c1c28023018e03448e441478102016c05f806f028e1ee41b5807712a9051e03d82330046047c06240bf80f601bc10e80bf034d04be15d919e817f020401180c70dd210dc21a829d0d9e1b0c391833d017d03460119130817f008ca2c40bb87ae0f442c440a18bd201ea040c06f07a2008c1e9807b0176034405080bf047e020451885ef025e104445f8b78817f0344518807b017e064c03d80d100de01943d48176814302840a3835b00de066414682ed00260f040da83ba8143051c1ad806f0332028413183c103a608140da815b0e91081654280a1828e0d6c0378199054202f41e081d30e9201dc13383550141064e1e883d308221a1c009415b856a0a8413183ba828f01ec01181470466064c37480c302b61d0c924419381a201ec11981778176064a0a3c07b00de0f441e9820501a202ec0bb40d180f6008c1198147018a091c068422f86be4f0a068c02301a201ec11981470189034606887ad047a1b542858361086e0094117829d086e10a43a4863f04d30af449f423d847a142c03d823300460a1406340d181a201ba133c3d707a2194a125c29321dd091e03b806e847b01ec01181d58466030a05dc07b07a20f4c0ea80bb05860ad487482330f322ccc2828178846701bc10ec3d107a6) (ReplayFast.packedGroup 6 0x9ee0f493aa81eb39149f68f6080e3009402f807110da440c4359181088e3a2c306823901ea190470f8725198635aa038c0250d0621b48818871111e21ac8c0844700be3a2c7128e27074a183411c80f51c3e15443b380710f2a179483940f58c1a337422f81cd0372131427184df1b9a439409180f484ef3ce413ad3ed1c39099e3a786830c8101b604b806c84b3049c0918dca849b460409184cd048e181427a424990461562123c0751d0908fe0f6906f1c19007e00f8ac6847b007c3154233803e25d2111c01f1301039600f80e4843b007c38740d5803e0352108c01f2549081600f917683bb007c38941d5803e49620e6c01f11ad072600f9282838f007c83841bb803e41f20dcc01f0875009e00f8026836b1de42a741a78d02307a0d2c23500f90686247858527e50666016940c802f005c20f92108323112ca34418f89be43920c5cc2f00ee2e5208bcd4b044100961278117031e1104012816d2135034e23e8d32804b009404b80d3274e377c01280971bc6112c0c780d300be045c662818b1bda37742338871223a21ac3fd910108c208ac0968deb02b315bc0f581588317007c2208d4d0202136426d92bf238d034e01280971bc6063c08b81990092062c00f8025022e063c04b8de3033201246f38ddd088211840698ded0e6a08ac8bb8079098a37a4235886b230244040c884f081a7007c0128117031e025c6f181990092112c662844100be353426284e509ce034c95f9188833318b46f384cd0896377c09287071bda008c39a846710d6460488084f7032319cc31340d38c0e379c2c1867925fa034a0c7c11715b6063c012908d1bc1063e08b8025012e378400981798e161c1a08bd41d02f2045c0c8909b046a063c7618eff1daa06648518ef6833337548f6418f82f2428c1e5818f02f2064484d823523d6047c11281170332068476381ed0e6a3a3445588b105f6420c0248cbf1ad63b220d0c11702f2064484d8235031e066401d941d28ea06820d1c1eb241506861e5909b044a012403a93f9081606842668a5d241e1cd464541a19e1e16640f5856f0b96425493f4199807647ac08f8f131dc21cd40cc8cbf1e32067e263911b09e906667708f1300924fe42058f1d017b15bc05e418f82f2045c0128ddd1bde378c0c790a31bcd06562cc81eb1809064608b8619002605e40128ee51d823bc46f0819121463ba20c9c01f088a0bcc22f84d71182460a0c8c3cb0322012465f83051dd63b4c8f688b310e211aa0c8c5ff05f622ac477859d1da5045e0bc8025022e1f8c0228ded1dfa3c7c01d81911e361a242de84748323102c9fc4117822e1a5455a8eee822f50740128ded022e37820bcc025012e37746f781791bda2cbc6f08025012e378c0c78de7274e377c115925310d64404104927e831f0f2c92985ff10d621a488082fb11de01240c5c3051bbd05ee341923282f3009404b941d047218340d881171bc205e49008de682f300942238ddd1bde378c0bc8deb0b7a08040f588cf0b3221c45da8c050f8e089c34685cb1bbe159c3a7864282f3150408f84470b063fec321847d0e4a3e7492941178c1a08e4223802d08ce4cc443585672302190c3929201022e379a0b6c2350125040600f8607088e353433c8461157a040446e85a9085648cc768866c828f11147a1410588264d42012c24f0049014694d8950804b05b40828ecd00a200940a38ec1119e21544358ec9220205de26b9201092240446a3822522d5051e76680290896051a0b6c105004a014400f803502da3b2c93d937f0f9e3b3c4288abd11ce3b220b6d46724aa3b020aec39f04e5056e54b8bb8820b4fb40124091a15a12440a5901118520242028c105004a4fb47668ec702b63b3c8548ecb005200d422588cf15a221c4434886d0b2a223c428910308c24c04028861304ba19c433b867f0eca040c25d872d0f21056e1e5925310d20bec024830503da008c7bf41478aea4cc2082c025028e056c014810527da42447654147804a056c014814702ba4dfc9f58eca828f160c0a393f30052017c54888cf03d221ac685918119ea1234304816184724fcc23e84470a82190c08f948082bb3b3c53e8f1c82b700940ad802927d63b020adc0252362051e01493eb1d8d05167d1846a8203007c3038461088625ec91e40f38e6a188c4078dd4804b093c7618d191a2a03cc77e80250c8e0402096c01f088226aa080c1e9045211b4438886d223a440c136827322fe01641b982dd00620932012c22903d200a468c8d15283a3bfc233886b10e221b488087fb223a440c746826d04e645fc02c824505ba00349a781bd10220092079c01f1d8607a468d804d00be111c07981011dca0414100841326a241345558beb0dae15fc6a6867b227615445f2410584720412080c147028a03ce7618029283a3bfc306823902023b940798583025903ce2a0844727e6190c23e850d1dee119444f80f282034bfc08041598c4e001c1948272828f513c77d41458472007c2238d4d08c2346c02f92290aca159c389933321ca137c77c412d80523bec8858ee5088e07a4026925310d621b43fd910320fe003409682270382159c8c4412d8e163b5208bce9f24e2012408f93148203480477b40f3823e13cc09884cd0091035e00f80af004d0346452880c819f1834111401985320a6c00c40ab8dae)))) (q (q (ReplayFast.packedGroup 6 0x40c1d081ec81c31114043c4d708be06e2038c1db14cd00660388018807300bca07401981c2110401c802501de00642258399026e021c95b830503da008c11d40878882112c1318bab08d221ac1828097258e024c24086891f6e131c48d8086826f110409b844b07964adc73d8097007650ec88f8f72826f11042258bab1116112c1e58e89012e024ca1d8fb681c300e4077801908960094070811305263a5c14c8f3d026e0a247c2429997560c147c2429388960f2ca1d8adb1fd1038601c802501de038400c4289845a08ee39a846510d646048808db281c3038411d82890226093c01d80970a360c1488f81ed0a9e3d044889084851308ec0898288826f029409b4289849e4b1c79d423b8226112c1e58097049e00ec738943b223e3d02070c44b17564aec070823b089611a44348bab012e0a24263851b113a153c48842898076025c182911f1f1108ee963828881c3017c95d822908962eac149823b1d02341c04b8235008a0382149d2bb0452112c23488731d4e21c488e886b0fba46044348bab0796017c149812305f613341238e350bfa0a64213829b812e00ec8c19167048605441368aef03010a6604b829900fe05242404299812e00ec22f9375037205442958535164a473a149ce951a0e025c96c8043008a421c589423b8796112c234886b098e21cc753886910c61f745d5812305f6055c085918f1f7904de11d813700f900e600c844b004a00e41cc8edf023e093c7b8844105e600ec04b846510e221cc88e8ea705260a5e11a800285270e749d58aef030d04ce2468133231900e60778019089600e4a34827f849e3cfa01cc02515b60a4c225846510e63a9c438911d00720c1413f80028073112c23288731d4e21a44288871223a21aca348d871b1600e474c4293956a3faa144c30509010786316800281df006401280ef012e093c01d8ab51ec23f6484d911f046a1a247d3839d1592076c6ce8a6700d503be012839901de017c0898d7f012e093c01d8f390452447c0228fdd01c208d47c09253073a00ec04b887110e6447475383f72756090c0f091bf00d6047c9ca40e18076025c1798aa1084e4ecc8b3918301c201a4354939115060ba454d40ef80be36fc04b803b156a3f6c220840b26c603848f3845f0bce01ee2a78ae8803301ec07780250896006472981131c42093c6ff8bab04ef18b470841f182a21e4a00cc025079600d446793ed005221ac434886d220243b442891031c2e014c0f8908104ee0064316824f0525006622091810c5a0a241168735024e0a3c3128423099613242b980190dbd0a267db8093013607b213bc24f1e7907c61278f7081df01ec012948b1c8902de39a844126a20fa423e856721a651e203dc02500f603bc22583cb291609dc14480b72876494c43581f12202093c6e483050527008c8de81ec83e300942258bab24a6112c43483cb287621443168dcb0f92120481c87f511cd02de012844b016e458c8c081f1088211841278205098a0a3c148c62d03d90a3e39a916483e3093c70140b7845202dc012828f08c2112c5d5805f0c26185412e862d0cb207c433f88c7158a19c40c1854f0baa31ea147c44b175618b470a428988960f2c01282891c4a093ca1d8df51b9a2eac146c3051c0d0a26012844b22c60a241278df48513460422582291756381c0a48305046a373409184cd1c6a2dbc33f8e2684ef0094077807b2916388c13b824f1c0109de012805f04ee395c012846d10d621cc753886910a221c488e8cf719e6112c3168003024e0e749bd8039030e05446ec80e9285a1f2409894310f0a39342a792a30b5d09de225846510d621a44288863079609dc72684c711ce297c0178b5884ef4604230844119f2007c3e48dd9048e50fc2fe847d03724fcc26f918c831718b49b381ec80f703bc127844b004a522c6fd8e1d1c8e1194434886310a21104225802500be062c724846104ee390c08c849f11ce374c1f8802f0b2a184c12e88350ce219dc0b5867f00f509de7248461088233b400f8615040a137c107d18d0305062e434886310a221ac8808229004a017c93f856727e6062c721854f2546046424f88e71ba62b8c61a802f0fea01dc2628191841e035a0c5c86b220208a493f856710d21104676845f039a062c3fa84c51b32060a0c5c86910a233b422583f50b2a49bc0c1d3f319ea472a077c0250322233c43590ed08e242047234071849e05e403840eb8a9e2f92038c18b004a01c413b4039a3020f2c09184cd287e091c27a847f090a180430182890f9a0cdc46c8739074a4d7c0c180eb01de12e40aa803880e31a540384289873a2a540c3864b1a490a1638581ec84ff049c1ce93ab030e0784074809710b501c6012844b08ca21ac8c08071082609fca45935108fa50fc74f8dd680e30094225846510d64604038948b050a37d2038c44b08ca21ac8c08071050b160c0b0c60d02c109de34a80f504ee160c3858285050f111c3069076850b1a0c2aa846d078221b4881828520d637ea142ce8b1c1a0e7411382391849062e2258025031600b497f869508e239120c5c69503150a0674f8e7683171c2c01283d9081e06440c5423f873a46d20c5c18b08e237ea0c5c2810d06233c4369103198608fc113818b15b10a062aa83c1119e3174436839d220608fa13fcf3d27da388213ed3ed1e71) (ReplayFast.packedGroup 6 0x94220807f01ea006c062809705e625fc112824b008a024c2de868915f211d48e18fab119e07ac438911d26d5092e34a80c587da00dc9fa802500fe03d400d8b0f018a092c8548dfa849709949d5862d000608a416740c5803600dc1f6807f161e4fd401280f50e16092c6fd937f0189092e8bc8707275638349bf8faa823345e49d5403780fe033479c8119051a03d4467886910a221c43e3911d10d61fec066801b07da09441148275006e0a8c0124119819a01fc79c83ed019a4464012870b1f020b5407a4105985e308c61587b9049501fe03f80cd0036112c1f68105023211041268b75004a1194435918122020a6c04b897f03da011404985bd0d1211d40808f768537112c1f6801b019a01fc0828119049a2dd4012846510e63a9c438911d0882025c76f82f301a6047c112868905362ba422f854e849b110422583ed2312159c126846510da440c15c82250a820524011927b1c0109361f693f5004a0934112854102920a561148508849b233c434885110e21f1c88e886b0ff600de22581eb26d6172c00385cf04e609b4372859b052a1aec16c82a706e6204440d803709460fca08cc3c5049a046413f856f10c104661f688cf10e244741518025056a047c0988149119e21c488e81eb2756000c114829f02310ad601d8097237e103498742a3812e04f46b191bf057e01f2126c2b504020fb40f593ed0545041600d80cd00fe0b7c34a870b088e0fb48c49119004a49c408f8131049a112c232886d220621ac8c083ed24f63724a1f847d02090936225846510d2218c43887c7223a21ac8c085670c322acc1e581eb27da4eac42785cb19a6385466a8ccf1b96165c39f84cd287e120427a86bf286a129412642df8e16112c16f813d08ca21c4436911d22061a5417083ed05b6009216fc4471c164c0c22583ed01320094232886d22060b7c170d27b1be90b7e225846510da440c438911d0e160b6e93d81eb2756381a03fc0cd00360fb400c813d22320b6c9fa83cb1e7a2c1c04c93ed1d2e01fc7108f6b084e46147f442dba7ea3f9a16ac8cf05a707ac438911d27550b3e46790a910d621c470691010ff644740ac40f5819a006c1f680191fb211045ba90eb01e90b0e8c0910102010ae6435886d2202440c93d8e010c4e1cd414842b5a15237d2151c4111c4607de1e28be682274aec7b040fb827a45a2069ce0b05e6047c112829e819b093c009911907da517400c40c58e0e3d9200dc3ed0b82006406283ed0b8200647c883ed0b82006409e801b019a4c0c00940cd87da170404c80188037006c55981f707da170400c813d08961184583809927ea446414692f304be3a6445388951b1a388c91684cd085a03340a881671fc611ac434885110c6385c293859527bd006e1f685c10032006c062d215084e46140fb401b87da170400c813d242e044c1f685c1003204f415a82a30c3207dc15c801b002637d200dc44b27de04f46988b0701323e0c0b28e71223e4df407d8f3b003607b4062812501a50ae608983ed0b82006409e82b5054618640fb844b08ce21ac8c0910127da004c09e8cdd01323e0c88f937d01f6006c70380c508fa09f2089c2b504ea044c79c4275a57609d2159c4cd0a8d0a768809219240e2a1a13ec735207a23ba0fdc4e1037107de1f685c1003204f490b83ed0b8200640fd9215027a028c03e82b503ee111c58382b883f70ad40fb827d0566004c71141f783ee0fb42e08f91003107de14e861904fa0fb42e08019027a0ad415180990026229c7128d8f084e358c96d81fb03ee48b214ec3ed0b82006409e921704fa0a7415a861907da170400c813d0796494c7b58871223a2c1c04c80131b9a01f47388d63237e0afe1128dc2853b09f415a83ed0b8200642ff861908960f2c9298869160e004c14e8e1d282a499c7eb427d87da170400c813d242e170415982bf056a09f416193ed23623d02161d4671fb909f61f6801907962c1c009827d1ed64fb473842bf85660fb42e08019027a0ad4583809900fa093c15cc28d0026225474c8a73024a0a5a15ac3ed0b824fd400c42b387da170488c8018855f117ca41429f90e63a9c438911d08c20a6a14ec0131d250a360098fda82030404144c67328f1079e1468dcc82db049c84b411988960f2c740943b1f11040639a861f051d03de23082048033006407b816d004a04041228289222a1184225846510d2218ca45805f053a04646c48cc103cd0a762308cef02590a26144816d888a05b2144c44b08ca21a4431948b088a387c08c84611b9a1374102416d812e05b417941e7834211140a584912022081c119857d231a44ec92340dd8bfa052c900849120220374112921a8203044c012810108e2052c8f481e6820304048514245888a075630981d483cf49c472941018136017c00986070cf204042308c9681ef006407b829c83c70894610802281ef044c1448b89004a47a490082250296522c2228cd719b6093c6fa925318be21ac43888690ad215cc880911d1d1a1c949d38e07273a355c1fb872b1c4e078c0f3824502a6387c07b8037099e1fd2144c0250226522c8f48e250896119443488631b12376c08c82891c9d0a7600c802502be0a4c55a9201046a0a740018d8923d237644448f6f1c990a768f48e22853304845c64293a9160092144c45f026f18b47b340ef847e)) (q (ReplayFast.packedGroup 6 0x1ea069c05d031a034c1bc4389840223b21bdd04d26a22b342ae920881a7034c220837b004a116c6f481f3040208a45db8235090208bc1c0c213041652540dc437b81a600641bd820103d611b4438911d1aae2fec240854f1842053c112826d04e6090c35988f106ff4d147a8437ba5ca38b2069c44101a6354c01240d38882354c236886b220200642208edf012e034c179807b15d24024112850724fe159c99c437980ba00640c690050f36392c9498f1486ef4b9472643658aea4a220c6c18d22960d920c6c365031a4fd41b4c0131fc506361b4805d06ca004c7eb809900323f0c46d8163008e116c48e8b071d2a3dac7f28ae90b5a4dcc0c6840308f213521b4d3f506cb01741b2810306d2028400c910d1e910dc60f18c5e86d3017c050836700323d221b2c05d00260da41b8805f034220141b28db708b6101419f935125de12245354369802601741b483719dd600647e1836f2526387a1b7c409012e23521b4c05d049a017c1b2845b008e10141ff904d0bae0d9c2a88e5103d22fea1b3c44108b610149a8904d008e0ffc2d593490156077423985b103f236c42a784af0f8618b40974365803238b4198d2930049093604b807a833729ac977405d83360174126914b20423d5478288051c7208a401481e9274e12041ce82731016440c8a6910d1fe1093602e902127ea40547aa8f05049a38e4316848104560e740f48331204650cc8f6433183f23fc401a8127073a1402126c40b04523c143168481016e09342ff9022849b36b46d5806c80bb01747aa9021203e4e9c240822b22963c141ce81eb0fda407c2b78f5503d608ac88087fb0c4e001c198814b23d208045b2405d849a01740cdc0131f9901763238f552042407c0cd805d2366110465c81eb0ade300c1009045174e32a42cc8ff0833740547aa9021203e110402e84810e6a08ac62081eb181a080490a8f0503360e74639405d888240842ff8647202a3d5480f822903d615bc93f88b3046a0c1484d89b1135e2edc61f941310420804033805d1a7e22e2126d0211eaa407c126872506ce3f341b28481045600b44bc4367849a408c7aa9021203e18b465c81eb0ade300c100844108c20bcc0ee8a7117ae4fca126d023202a3d54810901f204a0d9c1b484810e6a08ac62081eb0ade3034659820116ea066c2a7824c86d30da405f854e86d302fc810901f1eaa07ac114836904020dae11a8bb686d3407c0f590210452408480f856f193e30ec5fd90b118f606d4033835723d50d9e80a8f552042407c7e6856d09060f6c42688b322ba013c1b2d021203e3f342b683c5045208d461f4363889e4fba1b0ce050efa1c6c0dc435f878203bc634414588b6011c3b3844d10d2051432b88630486165447885290805051622d804708aa1d9c43888690cae22ec431859522fa100c210814486bb00646fb435980323cd21aac54d06310d4e21892368507098c011406f83d201ba0cdc283033502ae37780aa822f10e408b434195120d02059c4df01650d46221923a869f2c249c2434d887a2ae21a5c17919d50d260bc924e86871e1c54c43418cb22a8a19fc40507c90cf61f18400816702cc2534337804a3bd2195cca30656329219acca7194a1e2c63443338cca523456141b58f8606d43de432f8dfe1ef2195c789194d0c96010847a86472c341f78b8e83b32ffc0ec8bfc82d705ac7d8431f8dde506a08dc0af2816046a18ec31d18a2315a18ec31f06520c74629431f988e0c5c6254319994e328c3c68c68823b0c7c60a811d189a0c6462a431f872e0c9460a409194f6024218dc7550d610b6616c846a845f2a4c5db8bcd00ee2d9418d831506462f045ee8c0d05ca08ba189c131222d0c265b391a922fd0c0e3c3854c860300348bf42ff83d22a4a17ec41517d50bde1008dc084bf11347d641458932148a047c14520fd00fe01d824f08c2097c01f84ab011d012e978804a85df14dc33b42e99ab21fda171c86f23a50b861218a9485bf120c79540d9a23a48ba025c4070fde44b40259064807f00ec59582bb01b207fc01f42db90ae39d216cc86b230246ba16ac25d116a447c5c38d9e819b00d406641438286013a0ebc41303ad05769fd815c859f1c2c8ec415d8d5613a434d858e81a30e7c39886f302ba03443cb408183e6049c1ce8080857f384c0f642b5857e013a153c2a7056a38ea15fc0ef1a8a3b1215cc49f18c90ad615381eb1bf10a9e0f481ef1ead0a7e22382f28537004c79e4293892244ec79392ee851b1e1c2a9428b8ada120c96741fb8c1607ea13ad2a3192909a623b84ac84cb0e547d8424da1621f0a125c7410f79050618b814083e3184c12e84610a3619c433b867f0eca431c0f885268233184c56240cda3ba3a2a04dc14f1c15024e321874f0d1901fe88090588037110404c80bf0125006600c811907da0a4a00cc01b23d2092c08c80cd003601fc04d90ad07da00642e084128137006c851809b1be901fe03f801b2402428c1f683d900260a2c00c85c10ada10441e28c808497033403f801b029647a422292b91c0104668a5801a819b006c8a591e907da006401285c10896119c436910310e24474066801b07da445400d93a705b503d60f593a70232000a062c14b1992428c8568491202202440328269019501fe0af801b849e006a01bc22d153d006e1f6803727ea) (q (ReplayFast.packedGroup 6 0x3f3a00bc017007201bc0a08067003201ec402900a80f745b407a802480cf05040378039197a017400b844102b2009400c8fff1b36019c805840b26c64d4423e8d33024e048c00181331d45019e0f5854f00f62fec033944a82b32dd40a0c06f0072017400b844d27ea009400c8e31013f07a4862846480df01bc02580a303ea086a037c44102b20cb40ac8039002e027c65e845b008e0504729846d10e21f1c0a590110922159c103806f24c10506023845b1b6e11b4436910300de0164074814b20221244a3880cb17b2081c36c86b10aba100a04fc09f1cb2152c0a0409f88da21b488188710f8e1244100806f028201642a5809f207d056601c815927ea153c65e83671e4218b41af415980724fd42a78141840201bc5fd409fa7e62fc42b384bd0b9d01be0f481eb1ca500e601c809f100a005c02e806f0072027c8b6802508d621a44318871223a21ac880801900be11349d390a32402052c9588d89202242b42488225004202c42b38bd900ca032c1bf862705d61b6415685530e4a0af415b82e50fb61ef40d48765048646b41fb8e82813f00e40a0840b289601bc01c814108164d4402e92a3013d050601c824d00de017401c83af013f2cf455880a3213605d45728ae9031206740cb854d15022b24531852105ba2c0c3ce834702822c02037c03903ea00e402580a3043500e600b805d00de00e43b1802508d600644398ea706624e9c70494531b12373a047c22b02b100e6037801700ba00e49fa80250032023c9498e2a811f0094235886b2202460400c805f098e0404047809f03ca38242a78229057f08d461d409f8b0a15f4235886b2302006423e82bf1a6650fc6aa811f013e3a0a0f2c0190b824d442f485ed0baa153c5178a2d19462fec6508c8f22e61ae49e581e511a2169215fc47d1a66047c6b9408fa7e611f42a78a2f145a327c16c861b280100e602e801700de080400c82bf004a11ac4359181220200e47178e2b020208a40f5836b1c1100e6100802508d621a44318871223a00640f48d57132626443168f931f1e006422684c722e63e5c01c808e857f005c00c805d00de080405f82ff08d621ac8c091010ff609f415f8e091f2608a404780290ade4fa217fc0191c56026417f43659abe4fca037c441075a01bc196c40503420ddc9a8406f87620eb400b805d0452017c226846910d621c4880911d0f8e0cb4226846910d644046db845b008e01bc2b393f306ca30ec5748077076501be226846910d2218c435910118be18841b4806e876712441bfd3f322d6144a196d3a704022a4c5fd8bb704da01dc1218db708b623c41b2832d06fe2c72196c0e915262edc13980770d660cb45b243658882122424784fb06c90cb69f98bf10ace189c19684bd0b9e3b721d8c763075b005c02e892b27ea0eb41b384050aa231ea1d6d3f5008e1134100854f145a28bc2318bfb10d621a4587931310c6131c2ff940f00dd09f68ae867304f90cf62a78a2d145e4c6214bc1eb0ade496a106c56f27d241fa0ebd2ab0f89033602380d6802f017400b93f5019a039c0eb88051fea0ebc24f809715c9075e1cc854f1fea127c1d78c94819b005c02e902f27ea3c2471e8b1b1fea033471e8f0901da07a402c87d5231648046c48eaf28a60a5a066c54f06160eb2061c4790186032200bc33d0ec60ec40668201054e0cf400b844103ae0ecc10082a7176e0e9c5ec838f01322c1c22d92d709d208340dc43b5997230321d9c017202e02fc0278735181a32e49f986d30765075e06683b1054e075a1d9c761045d0ec65ba833c875f4a8c256838f27e50de624f8b45193a12f4646433d875e12449f983af019a0de419e804708b608041538bf10296081c2018bf5229212dc60543af819a0de42a783ad84020a9c5fd433d882642b4a2541b7836e05ca025c441243a3e2c025833c8753076c53443a78ade4ca21d0c2e5127d0e6e3de8f8711e10e3e34d92b48713216492f43698842503a066c0cd27ea1014826858526a211041b48377891236dc22d892b067e0d921b4c54f061618b41af8f0c861724ac1b3418d873a35020a1c4c70e6a13c2066d3f50199046e185811a819b0e6402e818d0342050c8088491029615f410380cd0d463fe46c9913b1a8e491c965418d8286063413ac0cd066d06360a18275098e07a4114854f031a11f458d80ed1ff201643e887d70faa460488e887909e2130c39286f124ba1f0a0c6d3f326a217b45d88a8d00ee06345b042759fde2c6c78141439c8233a47148ce51bca050c0d09011092236242be8dd122762224a488d46828738a424f854f02860da42b3827527e50da66f28e29093e0da4316804f1aca22246e84369a5460f8c6494143a6a24a8c63b4017844a08ac0a18540802307a401480170021030e85980c2802349fc9698011115d05060a08aba86cb29ac0dc418d823e049c996854081a700ec98b405d81a6028402e80d3031a0d947b483691bfa080401e8beb17f6104c9b98fb286d337f42d98ec886cb2dd400c8f4903ea00647a4821b880e512a069c21b01a606341b28099071101fe03f886a86cb0804725803d01322a4a10dc0d3031a086c1b480a3078a0d94578856f1fc1086e5ba80d3831a01740698f1720760de41bb40d3831a034c1bc838f031a004c70f81f3078a080410d438f80263f821bcc09723d2) (ReplayFast.packedGroup 6 0x27c008805d020602e46c480bb8022027c0e740b99eb202a4766844d039e02e470080191e9a03b4232886d22060c2c9c48f708173073c05c80e71e9902e600c8f5881534fd40e7409f802e110405d801100ba027c05c80a9065a017400880bb002e027c08180b9015202b622d804701ce428c0a584912022081c20191490aba162c95386d91a8e032c8a880c9268a4cd4056904b073502a60a191e9003237dc226846510e63a9c434886310d61fec3ee91011b12052c2489011240239cc2b3822509a6055c3e091ad24fe02a40874143888200940a1832d1d95050e226802501ce119443887c708b6011c6ee814b092240441038567080616548ad40b988823b1405c8143065a3b1405c8d891cea055c6fc8ec501da0a9c0f28306828737e458d8f4481733b140738edf16ee3d1408f82da813f005c05d80110206017405c844d0a9e027c0a180e70616062c6fd8fa51ec1062e226846510d646040c54185a3024d9c10d4143803211347a381431bee1194435887323023a9c9b3864d03da0c147394143812e2ba204fc54f089a00947638047098e11944348a2d10c6027ca078ece8173005c05d8011020601747628f530a9e06146fc80ed02863d1418580b91cea055c09182a7060d02e60238d39054204c40578541033a4fcc6b2877b15520d1415580b8833b3d5c1bd8201054e15bc1f18bf88287131c44693db02ae214c0a18e74830b039c1cc80971e8a127c1d78ae282874604a21401780ba004405d81430206005c105844d033a084c79c804708b647a46fa80ed08ca21a443988631d4e08647388157286a46b43e0818509321d9409083972692100c0f684150bbe1d443de421988b6011c22284dd043206e210dc30503d90866212821901ad084e02e801123c6005a087c10f024219d2105c0131d81079609086a0833b005c8f18358828702ec008805d00263cdc2268ec109d609346fa846510d621cc8c08ea702834d9c32681ed02570c1473840bba7ea01740088141028602ec095914b1e7104ae8f18140817711348f1809911b6054409e807d01762c1c73882b3024a21ec0958014828705040098358825717fc0958f4082834fd400b403188fa050a00bc0131e6d004600893a700ba005c00880130062000c8a58eef073a05040f28e9882833f447778b772526388a018c011274e050401880170026067402e820b042611ac4398ea72526381ca298dcc842701242698de1004a011c226846b10d221b44319103281e45fc3fa8ef0841706740a080310026004400b805d04160064109846b10e221cc88e8ea704364d641c9839d07ee03b48ea421b84f63df2109c4450506137407b8ed31de200a40f4846b10d644fc2fc91010ff6003474683290379082e26e8019088a386422d81b92402084c212419d80ba005c0088013006205049d38ee7009e0e740ce8e9103cb055c090814b171a20dc5aa419d9dce013c1ce822b1c3607a413984dd1dce013c1ce8e1b101a462c0768faf030905068a58010813f28bc8b940679d1e51247e440339b6e35d2018d1e90023005c02e801100263f6c03380311dde3f44711844d013d00c67e88e23089a1194436910310d2218c43587fb0fba00647e384c71b0e362c0f4917f0052016400680090016003c018803301e24c4c58380991d32236c09e815100fa3ed412f810f044a12e424d837d0382092416c4067849a3f442358871223a0a8a008c01700ba00440338141033a3ba4235886910c621c488e80191f821134114824d1c3a07a46ab80471f020c1411a8e93136226bc2699319281e3f720cec0191f8235fc114819d1c3a07a404c845b008e4b5c46d8aa115262cac12b820b04f2058c11a8cbb182e3e020cec0191f82028c9be8f8108d621ac43891010ff64474047836f1fb105660ab9436828301740088067002e0504126846b10d205640ce821b0266079210dc4c70679079671281a9a5263bc20cec019066238620acc24d040205640f481978a9e2fea0acc201078a05620a0c05d098e0044033801708d621c4434911d0282065c04c812b25ae247448d824322e63ae4712419780322c1c04c812b1d1e247417d8fc88283006426380a3123a246c8b9814103130dbc56d8fc88283028c48e891b28024df40a04159874e38820a0cae908d621ac8c083c515e2186c58091af0ebe1eac57f84bd01f2298a037c45923f5019e95d801080731d7c580401180de005c0098e1b1f96017401c80111f963b9c1148b1b1f7e011c03381408267184c12e905280232c1c74880750132170411484c71faa35e46be8d771af604ac7e985ff07ba11540088fbf0ad215cc22d92d711b6011c595825702c648b41dc82d10dee22dc3b2876b0f7a1c9490783cd0fce292a095c099160e4df416a403984020f1401c406f802e0174009806e80cf049c115880f098e08ac9b3912910f617fc431806680df01bc095813306de3efa099cfcb1dce08a40998141809e153c15f4133898e4d9c441887b1166218c8f68fd3246a054452f412b9f963b9c11484c71f9e0f142b78c3f02664cb2037cfcb014601bc0209037025501be7e58fbf01462c1c748807500de21ec159865c8257028c1148fcf078a15bc1d38c3f26fa013c39a8cb314da03e409e812b174204947484133851e449c8ae406f898e22749328fd280cf503c7e94039874e))))) (q (q (q (ReplayFast.packedGroup 6 0xb642248f708113116c8a5844105421864044816b03371a2402e87870c6e0d842a98319274e0f02044d14b054202245c48ecf0b663dca0c0c24f000a3d940c08f6127ea07940768ec6830300647a384410542101454e904d26a22b349a4857d0ba202ac0c08f5f030b035c02e4181803202747a3416b880a116c21e83e907ce1614244840507f60cfc0cd40dd90d6440406e415988ae0c0c151414180323862087c0191c61043636c858a81c7055c090826680b74b8402d408988ae10141fd8405087a115c1a683e6807b10f42489202800b093c0028df5007a05e470080891b9211b4435918105660a42044c7c9011237f40bc8e0127ea113416d8290811337f40bc8e01160e3774226818522c500f612780051bea380c2278ccb198e00646fb803d1b9201d40718e010bfe04346fe935701123772086d3f502b23772071ce03007a00646fb832d1c0600646fb8a9d007a13ac156403d960e377401e8e0124a621ac8c091010202086a01ec2a1003237dc22d8ccd06050016127803d000a0d6400c801b004a0a440bc820b1e99001601e824f06b2093c01e8019000a3d3a044c2db02460af2002c019011239cc266844f08ca21ac43991810fba3a9c9fa8025024600148d384f5021a0c5c1484089960e009422780190f923d24263862d03da35940938d5e807b00f4127808902f23cfc22d804701c64d5c76087c91ce2043c2d68403093211b409184cd01da13ac435886d10e6460443b8ea728f613d426091a702061c9437883970cfe06d2087c24f007a02240bc8f3f1e7a1774236859510e21f1c10940e3849e00f404481791e7e3cec235886b10d221cc8c088631d4e038c04c81411d81038e263844d08b6011c46d8fed02a2105412685ad272d035e0a2846c811300f41278f41089e34bc69580891d8203b4232886b10e646043ee8ea701ae1f247388075099a048c8d3818109ea0dd4002810d062e07b438581cf1e7d0016002800b19f5035e01e824f1e82113c0448ec108ca21cc753886910c6116c0238f3b098e193473880d702a23ed40d5825f0932049c3b39349080607b420a85db0e1602ea06bc04701ae23c410a942c81133d0404c8b0726ae39c479d8075027a446479f937d03da049416a403d849e1104087803d003e509c0238db70542070c3e480e3263e060c8fa86b10db21f6488f80890c5a447c3ed81698c26087c418807722a1038e087844102d21f64087403d866a4fd4275810f03f2116c02382a101c605ac20182bf11e213ac2a7844102f218b407b820103da04541958339044a01dc5b0803d08d601cc4398ecd1cfa3a9c32642bf888205e4330866b00ba1e1c8a7831c82d711043ec816981b603da071c0471b6e04c40718b53263e20d415f816881c704c40b582c30576038c1a0433591e6043e0878405159a16ac9a4845b09d60a849fa8a9d088241349a880ab061707740e682ff880a4d442468acd209a17442e993490a9e12bc185805d0fa625ca13cc1cd2319043e17f93f5021e09e414842d981da3b3213cc46d10d6460488082d91d9a3dc413c8f7685ff043c17f845b1b6e0a8404982a105450cb6150870b05450cae093812500910bfe27593f508b6153c22082ff0d1201743c38361063f0c7485093bf06690c7602e87870a9e0d5419583c126da0d6c2a042ff89d6043c156d3f50a9e1c2c0f682ff0882116c02382390c1a087490f86ab022e4be410a840308ee12bc27482bb025e0774156831c85ff116c02382fe821f1f249fa845b09d6110418f8689021e1e1c1b0810f0f0e15443c384410262453c041832b26da0d5218fc2a11b6e116c181d2710472183410e921f20f1024e21f860d046e51fc3a292e701250bfe478947f022a036c94380ce854708e415142fb84864b42175c30315d10b6e234886b2302440416cc1010566012216ac73509d635b44a9894d12b21eb42a642d1a1ce0932161c207091a12ba15fc0af249a47d4a4b42bda86e05540e742ab891a083a151c60d243e110422b9251039a137c08b801d03660c7c35841c3891a070a13cc0ed03c9099e07681810fe21fcc3ee91031aba0422126c44d1f69092622081dd14de32e49f9421383de482a105c46d058621aa0e4c4411a463c746b2848d08fa12540e482d91e29073e2ff84cd089e494c8b9886b10d20f3c1e69181224213d485d8733039d07967bd9252839f1ca494541ad846e1834133419d888e08dc30682870c861d3c05640f987821d7c20b4071807601c41d4806a81e71e1c33f80ba81a707ac2b79440814f090c2ca834a813b115c0e6403996ea00e2039c735014500e607c81790072029c0698073015a029c039809d25ae358c07981d10a9649ac0d640f981a600e405380730941034e04e803901f2034a0c5c72f0e623d8a0a1c1eb0711034e01d93b3081a034a09ac0191f8103ce04e88db02c600ec22d8135014e01cc96b8db724ce03e46b181d1224a03cc755840281e718342c985b90d321a943558aad037204fc31a9220815b1a3c0bc868c807348e401c40a381e6203c210939280732dd40568ab522da028c9be8787068600e2056d267015902e61e584cd103e21ec15940ada4720172054c0192001027e5318ae5097612e457f864515c101ce01d809d081236dc039405d80ba0044081809f1eb202a405c80bb00323d3488680ac821f) (ReplayFast.packedGroup 6 0x1e412e8835061a0ce20a2c003008e116c1128133045e1a2403c911f106a081429e80770a562d82099c45b0701041e016800504c6008410081e9002e225417e4021802e00b400280210c5a04cc0f48feb020e4d5c0a2402182ba480400b802d000a0a54010415d802e2acc0168005044a00840b581e9229605169ac8eee8043005c001802d000a098c01093f5022f10148268441008e116c6db8ab307ce158418582aa8043005c016800502663fac01081079fc605142354021805a005c0998feb0052041c0024017847205e401680051566098c6db845b0362087400b8233036a4c940cc40179b6e446422d821d047206c402384470c1a05e4559802d000a098c01081e90402005c181921f01261aac2a785b91762100c23b84af09d20aec38181dd0e421c6c37f8bff179630040ec8bfd06420df485d86b5105d024e22d8db702f2024c0ac4017804200b40028263037e005c22d821d060a05740ce401784720c4c00b40eb882a03aa00bc45b043a08e40bc8017022d06fe22382390c1a05e4016800504c6177404e8cd10426164c9104021953a4464016821f0042031e9ac8ee88043008410f870b005a05e454e9371000a119c438911d10d6460488c8263038a090c13888ad018e1a0c11f8ef2818f2a7488c845b043a13146db84470472183414386410b0215ec392940b15ae13d2010ca9d08b608746db844704721834016800504c60274668821309be439491081bf0c86008416790d1018e03a49a1821f805a07a4002419f84c607a49f84145912a098c7f18145002104ce44a8132831f0a2c236418795fa01bc20a40e38e5e0e7c311826f0f2a17f417d402d805a2a140c7402d82be1c2c74f8019005a038c7048e2b1b9e0494266817928460b7a016c70b1d3e08e4900818702f2038c0168e15223237bc6ed8121033d061e0af870b01c6061c10f8e43031e383488c8de708d621c488e82e103890906168846a843f113c22d821d24e2131408f82de830f1c2c0c342139b6e0904223845703f605e40ce821d0362137c8728199a46217720c3d119031e113c07187c9030e379c7068dd308da0b8c4388151223a0b84478418781c64464236886b23021f2410a844f088e0fb4071860d042613d43928199046d038e0af821f01c644643858025030e05e400c8f97073a089c8a04187a4a621c488e8025048e494c438911d089e20cc2b38447003208e49388e9f023e061c13d8e82848f006413d8f8e846f1834707421f82be087a119c45b1b6e110c30682390692190c8fc8350843f1c2c10f80e302f208cc11b82271f5508de10f82250056445c08f88bc8467038c10f83632232089c9498ed8843f087c0718179223251549498f1284470e7420e421f843e038c22788330ace098c30c8ab3033b183411b845b1b6e111c0ce821d050e190c8fc83a30e2a11dc18d421f81c6494c438911d07d6071622d88f10472087408a81c48437090ca3241078436002e929886d220621c488e886b0ff61f74227804703d24eac8bf827328ca00340058243037a0abc47883270622041c024421ba4a621c488e804707d6195210cc50f0e96088a10ac2151c1a379c0908dd2842b0cac12c8dde831f093c0c74213898a13340dc84571b9d067e45e8e48831f0014009815f000a004c0718dfb01c605e4701844f28d20012071c24f000a004c0af824f000a004c109824f000a00ac0c78ec7033e3d7c38581ed0502134c071419f849e063c1098ec7000a1c2c3e481ed1cee048400c8f4708ae05e47b2844f1a7a111c1508239043a137c07684651f7621cc7b08ea7037e06020c7c005049e084c10a870b03da3a7c195802b02f2063c232886b21da0f7c2b38447047218340c386431cf21c940cf42158426093c002870b03da00ac3e4832b1179084e12780052232004a0f2c44d0141063e227844d1ed9061e1e4846510d646042668fb9048d022622381fb050e063c10e4017882a4e1a002c24f002e0d741278089002e37d47018179000a37ec1508613274e03840b44089849e005c0448e0106ba005c12780051bf637d41508ccd08b606d2044c24f002e00146fd8b891be9005e1278089002e061c0028f39088a006479a8f3b02f21184235886d220623cc04c8ec101da4e2479e85ad01e6184c12e813301ee0ccc33b41878112093c00b8005048a3ce200bc089049e0d641278089000a3ce400b8f3f08b600a4044824f000a3ce40c38f3b22963b040f28e7109ba08720f2c4d301c60a120c3c24f0112001484f8f38830303bc0c340179e8217fc30c844f24a621a443181811e76051408180170d120e8c24c81e51d820864a1a8e7083cb0264583854b122632147384181a4a621ac0a5857722021114746872502a6040c97193a703d9022612780890302079400c8d3508c20a841098f4b082608040f793510a062f92109c0191a6a1184150812c83cb4e9c0bc81e5054205a60fc8db7008e452c23084412146052c24890111b1208cc103838f263e097441a86b1061a1b640b441e583f205e46db82a109ae03845d7860f27e64a9c6a34181849e0224002801b1d8e00647a381f90b663d82044c24f011206020d5c68900ba1e1c31b83610aa60f0418c4089803202247a78d3501222e247a64089a2960a8422d8db7011205ac0d581b59992183411c83030376487c99081168357)) (q (ReplayFast.packedGroup 6 0x7da005c00b001e0036006802d000a005c236886d220621ac3fd81f3045200a4106400d808e002c448802d001a000400292931dd9008611581ac80371eb41b6400d808e51b42208db7001611640168005002e07a41148029001a081441a93a701b6045498f8831227606bc24793f30ace07040a2846c801b005c0168005000208a40f493f5008e51b400586470c5a00349ac8f0f0e6a01cc0e4832a801b00049ac8edc8017002c00b8619000200b400282630d12006c208800c8037002c00c80c7002e006c2ff800b0c320004016800504c61a2400c819f01320cdc010925310d6440402cc22920b100860168005000207a41318201089e002c00b86190d1200647fe822917562edc11a8f92803700b4002800b0032000480681f32002005c30c82630d1208040cf809904520cdc5db820b046a3e5a005c00b002e1864000802d000a098c344801a8017002c00b8b89002e1864000837b005a00141318689033e07a4100804728da002c3b1802104520e9c5db83e300ee04dc22284d725520382005c0170c320004016800504c61a24005801b882a003613182f68017005c30c8001005a0014131868927ea08040f48197002e1864000802d000a07a4131820127ea1a2400680790bfe494c4359101045200a40059059176e08d47d3400d802e1864000802d000a098c344819f03d208049fa844104522edc03b8b65001a106c227802100fe11b2006c029002e00b40028229008e119ca32886b10e221b412187fb053a447488182af04e645fc02c832b06e60b74006817d075607040de883f0ae64ef2004c30103810006000802d00320024230801b00b63f0c226802d000a005c949822903d217e40129465005e026494b405b805a001413180170c320004004801b01e6011c037805b229600b4002801704c6045c7758ef3045200a40f4846b0bf244fc435800d115a1fec0a781bd054a030a02dc02d000a098c00b86190002002400d80f30a9a4de402d809915d217cc0f48a8c80b7006c004846d10d2218c2d68117000200b47748eeb098e11340f8401b801207e4007c01b021d0026000802d003203ac0048fc3002e00b4002801908d621a494985f9004a003c58380668013016c8a5801701d600b4000937102d617fc02d84eb000a119c435887110d221b488087fb223a440c114802903d245fc62f862326b209cc02c800d0012003c2b98eeb01e206f404580d70652198a075c05b00324434063c76302b9016e0758001005a001400c801700b63f0c7e48fc108d6131c2fc87f510d1016e016801901d600cc0009371002e05ac063809911b64b5c02d816304ae11e435784af222611cc0ccc13d292d031e0168005002e11a40f4886b018e44040d491ed060a06fa0b5c02d000a005c0ce8099045207a410d92d681d700040b580d9888200b40028263002e1864023845b1b6e4fd4202892b07fa41349a8847305fe07748c6400181d64d5c0cc80d909ae115c2228001040a0672000c1b500024e9c0168005002e4d5c141802d000a07a400581bfa6b23b4a0dac44f005a00142b1846681b303ac22b804701b216b40d5806e835b2eac093880e8357184c12e82ef106903660cc80eb26ae011c0168005002e067411481e9018e494c0d4887101b20aba063c02d018d06a69298869005a00140f4801726b217e402484cd0fe9067601681a900090666075935700be36dc22b8441080a0fa40e1827881d700b4075800482d74fd40874167802e00b4002846910d605868c0910104f9057619b8117805a4a4c002410f805a0cc400240918cfe017200bc017022e043c00c8117002e00b470c8ce302ba0244715415d822e005c0168e190fc600140b08e2f03d605e467194231566057404c8e2d004a11ac438911d27561c2c7044161822e005c0168e1902c249547154161822e005c0168e190b0605e4a11846510d646040b04117805a001400c8017022e3f1c0b38019201e07a400d816a82cf00b40028019002e045c7e3925310e244740f0827b27ea009208bc02d000a005c0b3811703d205e400c846d10e244749d5870b1f2d059e00b802d000a07a40b3416ba6b200920b3c7e301321924012415d88be49c410e811f098a4b9c1b24117a232009207ac099233503ae94980250bf2059c04c802f26e9024e223860d19a20a8a00bc017012600b471180eb0ec637b40028ab302d603d472940eb805a001400b809304c6388c9fa8ded022e394c0f5846d10e244749d581e08127116c6db8ab301d606d40bc8a9d088e011c22d8db7005a0014131860d0472446410e8303012606c490f854f0d5616e42018477095e13a415d81dd0e361bfc320868d0f7e1c2c09740eb82be005c559802d02ba387c0bc8e25088e08e488c80d71c4e00b400282630a9e06641008e2103d603aa0ccc02d000a1a0c0d68c3b044e381a0aec02d02ba427c70e415d805a00149ab81791c4a113c6f0846510e63a9c438911d04c6084c7038227044505164008872826f00b4002876304c605ac0f482010d1200441468bfa820f153404c831e80f34d647894021a6b23c7200bc45b002e00b40028ab304c6008408393f5088201e49d3813702d206aa03cc02d000a005c01081070882098c9fa82010c5a07a4001829500f2153c89f8a8d176201dc0998b61062a2f2a03cc04704c602740a28bb70d12) (q (ReplayFast.packedGroup 6 0x8c894402d800600041b78fc2804b47a4000400f800200e4012400d83da062c0814005801600148f1800d00064aec050400da3c60004052800d27ee1202006c003078a00b2002c00b000a0004131803900be000c1e28019001e113401b854f08d221a4431803b012e00cc0068ae70d120944230923500da4bec2638151081a19849cb8524806f006400082630072017c0018445012e00cc5bb82f31c1600fc0a780710d1202ec4568ac8801f00040018fe10ade08a462f8adb1fc900160058001000a093c01c854f00063cf400083c50ade025c5734005800a000c0f2846910d6440479e80010ade078c93f80408017093c007800b0026000401c805f000600dc01d845f00b20064019836f25b64b1c04b91671d1e010c0a88123210e01ac23680e920250166000802586de0092020cadb1e8100de000800300320dbc7e0400b849e002c0078003006e063c95d829a806f513c089400b849e003c0008097006e000c1e2851b008216740018023001601647c2400b8046000401c805903da07ac2b7846d00322b545738af118be5114547886b10e215543d687a300d21fec3e38af515ee298400385cb05ae002c40840418b3a000401c80250082000c76082291da601cc08f832b00fa138c0c840598e6a049c051403780063f6479c8251045207ac2368c5f10d621c47ee9101223a1f1c0458058805b15d400080a5046200da00bc0030269003e0c98000800b2964000400380062b6c0004003801e001400092dd005a016c0018cc9000200e401280191f2e3d3c00b900c801f003c9d38002801f00040018805000200b401c805b0006003c01280191e9e3e5c807900d073a08ac0f5913e80b70064000800300b6186455980c480b700b400280030002016c03b8f4d00f6402a03bc02d00060dc4104800280b72014000402d8006000421e92b6801f10f46a94005800207d4001c005000602a400786950001003e00c8003000a00047ff809721360894007912f18bd003e1cc80008007000434a801900060014000900f012e426c8f58225023e01cc4bf8f968007006400086950002025c84d824f007200b48f58071044a0014227802500b60e6400786890ffa000a02dc001007200940f6823b1e9900b64bf8000802f0b4c236400f889e11a44359101230200640808c5f0ade3e4a002c0e7000300b4000800f028201dc053802d002e0014114802d001e000400b800500b6387c235886b220221a44318871111e44743fd844d00ee098c30c80791c4208041e2856f03d6023c0ef8bb280f3378470f804708b2098c30c85ad01e601bc713849901c601e202dc05b088a075403bc02d001e000402d80772296378203bc05b005a003c00080771c3e011c22d80170c3200141318e2501ae017434482c10932113c235886910c650d46e684dd10d64404438911d088a079c09c822b07ee3a341218725291e23c203bc02d000a005c02d8229005a003c0008e25002e494c43591011d1a1c942228e25274e381c9718e270296054a02dc00f005a000470e805b00ee01fc053c09911e501fe02d8099002e00b400780011c4a17fc70f84c708b6011c00282630c32236c45b81510ece017434483a30932090203bc047001e00b40008e1d01ea016e007802d000a00046f0801700b6387c226846b175621ac434807723021f7443181e7024651ec8d68675021501e6a1a81e680b700b4007800100ee3894023818700b6106c0078001005a01e4710807f08d901e622d804700f1016e007802d000201dc712846910d621c4880911d0f8e011c0078187005a000422d805b1c4201e62d681aa80ef003c01680050002378466d8017089e494c5d5886b10d21f7403b81e6801f003c00b802d000a0004055941f08d221c488e886b0ff6440400c80a71c5601e46718cdf08c24e9c0968e09011e38ba055c0010032029c715855b00f1029e31680190002005c01680050c32382402b816680f3000400c8e33002e01e45c48e2a80f300640008e332846338400b846902ce21ac4348e090fba02fc1828de31b9e01de0918076801f003c03c80a70882116c0238017005a001423688710f8e20d410280db080616540d140a78882170422d8017005a001413186190d1201743c38361014e1d8c0cd40a7802e1864016800504c601743c38107001901e6007807908da21ac8808871223a1f1c02dc5c1002e00b40028263045215bc0f5805b0117172c13685fd014d01e600b807901c203742364079802e000403c8e490bfe494c03fc86b2202016a03cc04701ea005c016800508da21ac4349181220209f403c4077889e17fc03a80ff00ed01e600080170f9218b410a8ccf1b96377c70a8cd300ea17fc2278077839e055400a405b805a001402c8016801f011c00080170c32003c2028cf100b601dc72580791c8a4e9c0b44079800211340b3827680ef110400080f51bd611b44359181220201dc0ea8e4480ef000400b802d000a371413b405b800200b40028263002e186472a868924a621ac880805b030a392a02dc01702ee000472a8017005a001472291ed04ed003e00b8619001e07e41bd400f801e40d488680d8801f4d2422d8047088251b482693510ac20734055400d85d60172005c89b21ee1dcc3b682b10d22169a000c00b005a001400c800d002e098c00084111f8a07cc7e286190402) (ReplayFast.packedGroup 6 0x4eb403380bd00d9008e0088013026a04b409b85ff009e1cd40938023005206fc05b87d1008a45340164045802604d409b845b080a1a240ea8001040209246064031801600c402480970026013c022805502ee030c1cc947502d602f403f4055812e061c01d804f073a004c02a8edf0732426c344807118d215542a7808d08be4dd494d82490a6203f43de4055809e03d40fe82830bfe22c4894908301c60acc3e4808a8093002c01880130092013c093804100aa02ec0bb822b038a05b202ac05503ea053c458822b0bfe44a484180fb05661f2403b405581da05b43f887f32202440c8f6819b0289012600580131256116c0278031073a0104024868904020004027812716ca2f745fd8249025e04a46068b1d0e6a03b40a74049888236dc202809d209a2b342a794928083013c07a80f90506030c0f481ec8063004c027815d0272035c1018735088200c404b80e7275a015c19b804907964652018c04f03e222ac428815d027217fc00b80310272015c19b93db01fe1f240248075017100c602781f11162420c00980d702721cd402084411a3a0554202809d26a200c407f4041802e07a409c80590d1208041da83a680171a54027800b014a049c0968011008200b401a80ed022e02140278e9f00da222401480550676029c03387d508be02248c5868303010106052845b002203b40278127010a3a7c10e806d098a20e409a8093153a029c0008157060d00ae02d80a3111200da005c695009e002c06080bb02da03b401587f30186440c6ad816b153a3a2c02040c1801604140d680f902d205f402782390362089c0ac803f0182017c20985bd1859030611c927124da160c9f0828701821a0c99d85551871056611c8a9d02b200042a781e6835b013c113804f02da1fdc88e8ea4833707a401a9382820b013c1ce83d90336103c11392710fc608e4082419b824e116c0d6821c805705b46d08b668017057434a8cc3088e005c0058337006a0c2406b827501fe117c0fd819b0b064f84015804f014215541e0818f23b21fe20cdc33726fe0162015cd1d02aa1a0c044400b802e013c023800b01ae089c00b8a9d00b207cc68e815502b208e4100854f1761002e0158b67109a211442587ff20ba420c79980ff0f92012426681df0e4a066c30682390ace002c0f48227238107f607a91ed018507d60a791ed017507c60ae91ed0271049609f8124834b4fd4061413f827e02640d24125a232013c9fa801301d6030c09a80f5160e47b439a808b11621334092917a801307a4014910320b600220f6d1ed073a50ca0f3cbb1040207f42e082ed05ea0b9c6128c3d18320e941ce87708327064c80890ad24aa15fc209913b08b651fa0f2c22b04e5078e0bc80f483c30e7439a80d281df1d7c1e080ef18d905061d28ba8800b04dc09c804f073a045400281408217013c3af83c10216105a0eac04f02561cd4100800100ce07545b441df899a04946de41d98042013c39a82010002017c54b81d58ade32e45b140918f0e0242085c72f0e6a042a0e7c5750ade03620e6c22d009d072e26e81b883932214753816c838b06fc3f841c3824651ec43e918e837f460439a82890c4906f60f5803681fb03f417a806a836b296c56084b9157d06b62628866835718b402740b9809e02e402441a9860a013a0d1d1ed0e6a2d1a038c35700e1034e11480d282371a7c08d40f382f203ca0cfc4511609067621c83528337111c11b40b589ca02d2028c45f00a1065e86f877d0e36143a0c9c587092a4f8204ec40507ce0fa404e849c83234e9c027400180020a9a0c7c0010569062e0009412831300040e54187800218420c2c00120a105f60008ce482ef0004816416b800240a20b4c00119d1059e0008da8809f00040274163800236420aec0011e1505560008d2082a70004813414f800238f20a2c0011fe90506000902e82730004784413780023d6209ac0011e6d04b60008f5a825700047a94117800234e208ac0012031044e0008da6821f000480b410b80024072083c00120290406000902481ff000478240fb800238e207cc0011c3503d60008fd081e300047df40eb80023f2a071c0011f9903760008fd481b300047e740d780023b9a063c0011af103160008d7c818700047e940bf8002408a05dc0011c7d02ae000901a8153000481840a780023d52052c0011d89028e0008eac81430004786409f80023c0a045c0011d2101fe0008eb080f70004754407980023aca03bc0011ba101ce0008e9c80db000473a406780023d5a02fc0011c75016e000901e80b300047834043800240aa020c0011fed00fe0008e28806f00047f9403380023fba016c0011e89009e0008d92804b00047fc4021800238da00cc0011c81005e0008de4802300046fc400f81f600e2001c00100723b12000c0030001002e1109227004d000e34a8002800b1cc407c4003956a000c002800b0002098c01c8eef00323f1c44a809706de235496b88db15d23f9c121846d03d621c4549911d00d2027c138852f074a0042005c00304fe0016005824f000a009400792bb000200e402c80190006062400c802d08d621a411480010006191c04b836f002e00847be8235060a23fc033400f804a002c12780050006028455a800f0006000479c8041000600041b78f350796131c2ff803322e601d4095403383da)))) (q (q (ReplayFast.packedGroup 6 0x2a012c7790121000e21e9339243a0f9c205800300560aec1278039058e0f0c31b80ad059643341668567087a2a9c01d802508be135c02892ef042e05bc072804a804b093c05680390f06154c18c80250086040c0808143015100ee21e8aa7246a0b3416582bb2536067407b402b887a48741f3840b2672000c16590cd059a0b1c15d8aa7007600ac230911f04ba03dc309806500a209a433b86710f461e7c5a0402b8f0e000c166843d07ce102c99c8aa7049e00ac2a280450e9a15fc2c3913b0a2e0aec99c814d127e4dda015c78700060b3421e83e708164ce4553824f0056011422f84d701660862015c43d00c1000e21e83e70816487499c8aa7049e00ec01582c9009212cc001803d0f0e016c02280618e9a4d7202dc43d243a0f9c2059339058a43341648aa70076118413082650cee10e42af850f0e960a4a01ec43d243a0f9c205933900560b14866803b049e02b401e826104ca19ba01ec43d07ce102c31b824f015a000c90e803b005601242598039032e2d0403281db165600f418c91910142009403c8101023e215a001c03b0056012412780390006154a024c45f02e2096a001c43d000648741f3840b267200ac16290cd154e093c3c3854500920e441ca805b008a11849cd405b8592521a024c43d0a8a000c015878705920f9c2058aa7049e00ec7d894870089000e01582b7058a10f41f3840b243a4ce4127803b009e01a403e8545096601fc7d880450b0e07fc37f805b072e01240358631071601840328071000602240164049887a0b2455393390afe161c89d82b707ce102c37f92470091016e15b843d07ce102c99c807d0a8a01a4127803b00fe3ec402285870dfe0b24553857f22760b140ff874d243a4334046805b070a0e0c3d3809508664afc19280ce80b7151402d80850b19023621e83e7081601a403e854500fe093c01d8fb101260112042c1bd005901fe03e854500d2013c21e83e708164ce415b824f070e0e441ca838d00fe01ac97d804480d71eb449f806a80ff01743a68587065d01f6127803925b2154a034c43d07ce102c99c824f007200ec3c383c1031e02b431b855318c631c4034808c805710f41f3840b2672093c01c803b00fa00ac3c383c1031e02b431b8c6318e201fc0428553011b4dd403284bd1675021612780390f0e0f040c78c6880ff093c01c87870782063c6348069849e00e43c383c10aa614c422f84d718ea0774368823d0eb500ae127803900fe00ac034813b02e501ae31887b9023901a621e83e7081601a499c402b80fe10f41f3840b267200ac034c45f09ae15145be92ef0a1e157c3a5858a805701f421e83e7243a12cc015808d009e10f490e824f005a00e419b839d07ce102c99c8587037a025c030806b1b3a01a45a1858c80d7093c01d806b03a249ac0da402b887a4874259807f00fa0f9c20593390ace093c01c802b010a0226027824f073a029c444813b00d900ae21e83e708164ce42b3824f007200ac042c00300b203fc044817902860572015c04f087a0f9c205921d26722a9c1278039010a02340bc874d0afe161c53a809300b6074c6ce87b707761e9c176913b0056026c24f80a7032a02fa04dcc990b320de405f402b8b0e00ac05a86092581016e02d849f18cd016e02d80bf0b3231ba049d3390c620a7a046c40b049e022691a8044810b093c01c80851b3a0eec1788b40810b318463284b7097231ac9da8b3880ff01f421e921d049e00e41e0818f004a01fc98284b30aa60ae4080407f849e10f41f3840b243a18dc056803900fa063c1e08c6318e212dc6338bad18d101f621e809a8097117c26b81b91f36150c2a2866900961dfa038c07100fa12e425b8b1f04d62c9a03ec07d097630cc1358bf280fb2c5c1358b2080e301c403e84bd17de09ac618407d97ee09ac61b4071963209ac591405f89d6015a02ac24f0269008601080f90063015c55a40218356008402a80fb001605e40a793f500be09540188541002e011c421830f024e0762018c011002e00c4098942b02ae01da02fc0fb007e05e40a784c7005e21ec9fa862d002e0a3c027402f84ba184c228849f08c2131c4288863033e148c0a88765012a19dc01783f880ab002c02a8179029e00849fa801704ba069c31681190022013c33f8735073a034c02f40678196454406a904a80ab05e49fa855527ea005c010814f00321cb4127862d00220f0411f805480af05e4005400d801a03ba02ac75f18d9012e27087190371012695f877704950116344805c806305240274023a8f2449c8f6400b849e04940058023012e027c09580ab0d2a004c075804b08823b7c1cc909b12fe51d4019811f0d12043c038804f00f6166442b839d020e31bc22f834e80470084011801301d618b40108023002603ac04f80311aca123424a87c9020e04c40578167022649343588b1b036603340194031822a04ac027822b013e0e74010818903d209cc406918b234d008e095809f0e16013c1ce80ed044e07a48d2400b824a00c40118013026a18b40054031824a00c400580970b3900c6005862d0016008c018801301ea03e407680448037048ca3d8b6d16de03743dc801a808b052407c8235060a020c03e808b226e048c11481e91616018c5ab4031802618b406b40238e16002e018800b002604d422080a5026e013c01180970732) (ReplayFast.packedGroup 6 0x47d4a05801f00a6008c030400d809e4fd4006805b00ce01a439a8127004d00362b3804f000a4fd4008800d00b2027c09c81f30e6a457445788870b96165456683e31aca0624013400d80220034007c1150102054a006c39d002201ec003c10f01da005a002c011156a000c01b802d0066051407881f304561cd49fa8441066e00848c4400387da003c001801d009a00140228ab5002a110400c804f000e46240068067024e01140348067009e1cd4013ccb9039a012c000815a801b003c001801d009a011455a801507da4454003c019009e00140078045156a0054001800700d601440069011215a36240a585e50532014a006c5550019001e0228027000e002a013c787000a003c0228ab5002a110403282a1202242b4248814b0afa1794024854500b900660078045156a18b400a4005800a009c0054005801e000c017844107da0014316906d009e0e7400e804d0002012c2098bd500ee03b400c4005805e00e4013800b04ba001422e8078800b00bc01c800f0006009c3168295009e0e7401d811f000900ee0078003005e18b4027839d004e002c32c86151512110401c801d009a020c01d82250d2e046c0c48004807700ec552818323ea083c9a88207016217942ea819d08f500ee5528441003e47d410780b3016212a2002c071000900d63d88050804f4804112802f001e000c00e81e90c5a009c027402f801e005455a815f0061003e8a5800f07da4fd401784110096000401a80d9223207dc0124035a2322ad2017d3f5001e01041f6800b081e118403681790a9a2ad4071849f0132075c63b4025956a03d2003c0250cfe22d2001c0030056004401a805f002a00e409c862d009e000c04f873500b6110400580f70c2613148bf87d10f9e460401784f501fe071c0c2400380b6017c00a80390c5a013c10181390882055468e9011029612440018567002200ec01a800922fe22bc40587d10f9e1fec4288007011e0a9402c80c90b0a02c453588e7010e03fa02fcab500be08e4900809e80f708ac093873502da18943f8401b849e006a00cc24f003100ee127803a804b093c012400d849e003203cc24f012101de12791a0800b093c0024071849e042a036c24f01e50176127805c8003093c000406b849e063a034c24f026d019e127812a80cb093c08b4063849e1a22030c24f014d016e12780a480a7093c0364051849e0f02016c24f0059012e12782008093144c94a85108087062c08384d300f500861ce85672881005e0f98d5b230e0792008c0170132004200bd0a30041004600880168083059401fd14b001500ee0f480a4807305e4005814b24e9009e0148035073a46640294023a87e21f4326401d8072004200cc20100022c52008c02100220642009cdb7004d00460088039004100468f4802302ea00641278013002a00441ce90a3003a0a946c48491202242b40a580770196019c0908f2f00c62d745c685e50001008e0ba8019049e004c00a8011073a05a40be830f01d236242489011029601dc065947102424d4c49f86d914d60b940708207064500760ba8019049e004c00a8011073a0c3c6c484912022052c03b8121003a46848fe8b72803b032c1d08b0c80333a7c127807702420c3c10880fb0032222401f401980ee084407d815702d205f422d81bb00320804000801d01b64d240c98414803b2d2c27f8ba48033116c0dd82110c1a00440b4817d02ea4c948fc923d02f60e8c00c85530782036c0a04015849e005400e82352402002a00ec01501ae2b6c07c8029007609740f18135046a0c149d386670672022c07581af003a0be441a8151239e070c3f080dd0ffe008c14b80d880770c149d3808b024603aa011c45d01e5005602a804f002a035c113802301d647a4245849301f200a40f491e901f203b4222839d018a031c53580e101c64a3c13980f1101a116c8c581cb02fe022a011c4eb00ae013c01d808b099a035c093801508fa03d401181a300a2030a01dc7c91d3e008e06b804f024e13ac113839d04c6005423e80f503c2042c01180d901e6030a00dc2270269005612781350092010c114803b01c6035c12780410116055c09a804900b603ac0e180dd0246012c027806101e6030c22a85ff002a21ec0918149007208d400d808316ae0aa4a23406181ae00ec12780410116016c075812301c60124025804f0292055c01c823516ae2d3434981b680b7035c01d824f00920644025c13501c601040458157007203e4115839d285603ac0a591710242055c2698809101a1f748c58109236e05fa024c0f5008b08e49008056808304c4020927101e90106a1880e9271a03ac09a80e3031a06a201dc0550f9200ec0a4803b01ae022c024803900a20114020814b01d500ee06b808b009200ec0258051809e078c115817901ae0e74131824504ba03ac085845d03c20362025c0d70092098c01c804b24e2010434580eb088a4cfa025c0d7009e0e745c6826301f2094c0f48b648077035c04580490076012c06e805701ea098c01c80f903d208a4005823516de2d5c33f82008097012c38580f480970e94024803b01d600e407c947b2746221201dc03901f2111426b803b0a2203d42a281e9045203b406e83a505d24d7a024c12302420644075404580be08440754043807207a407c403d83d609ca01dc4d727fd00e68f4802b95b6)) (q (ReplayFast.packedGroup 4 0x148f4914b029648040088225000e2ad400a9011092236242b3800100b60cdc02c813903e6116c0238009115e202c313826d0e4a090c6a388f109ae036c8648403019615740864001800a47a400192012296001c55a80152022111400680010ace08940088029002e003c0164017800a47a4900914b000e2ad400a90110002159c11280110012202c9d39201044a4dac027400f908e1f443fd81c1035e18b40998830801b00148a58007156a00548f4804b1b12052c031800d014600045b28121035500360038063000a452c55a8015240247a4808804b0ace004422281ef044a000c316804f001a00b4099822e801b00241ce880b0079001e0af800580ae00ac002862d0056001455a813f002900160278ab500220014003801500aa0364012801b0082026458381f30086038c045807511e60694031804b039e11544c992d2800f013c002892b0022000c00993f50882002c00693f319ea11f42468111098a005c0038059013e04e410181f3001e2024451809f0016011c22d80030026034405081e504da0e5c12188f101b6100c98f859523ea17340ee801f0eea1bc42a787be801f05840274007801e0e740038735024e072427b40178006004c246800b0222131423e8047009e016c03380690e6a049c27b80ed10fe21dc25f8499263e) (q (ReplayFast.packedGroup 2 0x60028003066e00b4027839d008a2ad400a801d02c6000400981a1202242b4248814b1b1215f42f6807303d244ec0908b5d028e00d46a34005800e001400a8ab502be001c00280310029001e8a58001007e0104023806f08f21abc0fc8003002604f47c180df24560662002c00103f2443400540018006) (ReplayFast.packedGroup 1 0x28003000244649fa8ab501e100060028003066e00740228ab5002a03b42208145005a18b4027839d0002002c0198461040a049c39a84c51b2d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35209 : (runProg 6 (evenMask 217) (s35209,get4 s35209 0) p35209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h71 h74 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s35209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7785,(R u1 Z3 1)⟩,⟨(R Z1038 u82 82),(R Z4560 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1815,(R Z5402 u48 48),Z1815,Z1815⟩,⟨(R u37 Z2712 37),Z6826,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3746,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1237,(R (R Z4780 u8 8) u56 56),Z1237,Z1237⟩,⟨(R u44 Z2119 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2894,Z7343,Z2894,Z2894⟩⟩,⟨⟨(R Z616 u108 108),(R Z3996 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1473 u21 21),(R (R Z4899 u8 8) u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2361,Z6235,Z2361,Z2361⟩,⟨(R Z3103 u108 108),Z7460,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4271,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1571 27),Z5135,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,Z6552,Z2578,Z2578⟩,⟨Z3260,Z7691,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R Z7809 u104 104),(R u65 Z31 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4636 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z5452,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6844,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z387 71),Z3789,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4809 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2177 44),(R (R Z5843 u48 48) u56 56),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2936 121),Z7365,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z674,(R Z4040 u8 8),Z674,Z674⟩,⟨Z1509,Z4957,Z1509,Z1509⟩,⟨Z2401,(R Z6320 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z7487,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z821,Z4316,Z821,Z821⟩,⟨Z1622,(R Z5179 u56 56),Z1622,Z1622⟩,⟨Z2616,Z6598,Z2616,Z2616⟩,⟨Z3297,(R Z7709 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1141 70),Z4692,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z5504 u56 56),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2803,(R Z6862 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z504 74),Z3835,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1384 91),(R Z4851 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z5968,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 Z2953 57),Z7424,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4128,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1529,(R Z5022 u48 48),Z1529,Z1529⟩,⟨Z2433,Z6481,Z2433,Z2433⟩,⟨Z3186,Z7650,Z3186,Z3186⟩⟩,⟨⟨(R u18 Z906 18),(R Z4408 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1656,(R Z5348 u56 56),Z1656,Z1656⟩,⟨Z2647,Z6678,Z2647,Z2647⟩,⟨Z3314,Z7735,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z176,Z3665,Z176,Z176⟩,⟨(R u71 Z1194 71),(R Z4745 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5718 u48 48),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2839,Z7298,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z555 91),Z3877,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R (R Z4872 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z5995,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7442,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z754,Z4212,Z754,Z754⟩,⟨Z1545,(R Z5081 u48 48),Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z6521,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3209,Z7674,Z3209,Z3209⟩⟩,⟨⟨Z989,(R Z4488 u48 48),Z989,Z989⟩,⟨(R Z1737 u38 38),Z5371,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2683,Z6783,Z2683,Z2683⟩,⟨Z3447,Z7759,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7789,(R u1 Z8 1)⟩,⟨(R u85 Z1069 85),(R (R Z4576 u36 36) u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1854,Z5411,Z1854,Z1854⟩,⟨(R u101 Z2732 101),Z6830,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u71 Z334 71),Z3752,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1242,(R Z4788 u8 8),Z1242,Z1242⟩,⟨Z2148,(R (R Z5783 u36 36) u56 56),Z2148,Z2148⟩,⟨(R Z2908 u104 104),Z7349,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z640,(R Z4008 u8 8),Z640,Z640⟩,⟨(R u85 Z1487 85),(R Z4903 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2369,Z6302,Z2369,Z2369⟩,⟨(R u57 Z3112 57),(R Z7465 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z807,Z4284,Z807,Z807⟩,⟨(R u91 Z1586 91),(R Z5141 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,Z6558,Z2588,Z2588⟩,⟨Z3265,Z7695,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3593,(R Z7813 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1108 18),(R Z4652 u48 48),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1890 101),Z5462,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,(R Z6848 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z406,Z3805,Z406,Z406⟩,⟨(R u74 Z1345 74),(R Z4829 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2209,(R Z5853 u56 56),Z2209,Z2209⟩,⟨(R u121 Z2941 121),(R Z7371 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4060,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1513,Z4980,Z1513,Z1513⟩,⟨(R Z2407 u48 48),Z6452,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3166,Z7637,Z3166,Z3166⟩⟩,⟨⟨Z827,(R Z4344 u48 48),Z827,Z827⟩,⟨Z1628,(R Z5261 u48 48),Z1628,Z1628⟩,⟨Z2621,(R Z6608 u104 104),Z2621,Z2621⟩,⟨Z3301,Z7720,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1170 u21 21),Z4708,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1958,Z5596,Z1958,Z1958⟩,⟨Z2817,Z6872,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3858,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1389 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),Z5982,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2973 121),Z7429,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4156,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1533,(R Z5039 u48 48),Z1533,Z1533⟩,⟨Z2471,Z6486,Z2471,Z2471⟩,⟨Z3195,Z7655,Z3195,Z3195⟩⟩,⟨⟨(R u27 Z941 27),(R Z4432 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5352,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2662,Z6767,Z2662,Z2662⟩,⟨Z3331,Z7739,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3689,Z187,Z187⟩,⟨Z1206,(R Z4754 u8 8),Z1206,Z1206⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z5734 u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2847,Z7303,Z2847,Z2847⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨(R u91 Z1423 91),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,(R Z6000 u104 104),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7447,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4240 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1549,Z5086,Z1549,Z1549⟩,⟨(R u18 Z2548 18),Z6526,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3220,Z7678,Z3220,Z3220⟩⟩,⟨⟨(R u18 Z1001 18),Z4512,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1761 u66 66),(R Z5377 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2687,Z6788,Z2687,Z2687⟩,⟨Z3460,Z7764,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z7795,(R u1 Z13 1)⟩,⟨(R u85 Z1075 85),(R Z4596 u48 48),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z1867 u104 104),Z5416,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u101 Z2740 101),Z6835,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3763,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1246,(R Z4794 u8 8),Z1246,Z1246⟩,⟨(R u74 Z2161 74),(R Z5799 u48 48),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2923 57),(R Z7354 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z654,(R (R Z4021 u8 8) u48 48),Z654,Z654⟩,⟨Z1501,Z4924,Z1501,Z1501⟩,⟨Z2377,Z6311,Z2377,Z2377⟩,⟨(R u121 Z3132 121),Z7476,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z812,(R Z4297 u56 56),Z812,Z812⟩,⟨(R u91 Z1596 91),Z5146,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u82 82),(R Z6570 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R (R Z3285 u48 48) u56 56),Z7700,(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R Z7817 u104 104),(R u1 Z90 1)⟩,⟨(R u85 (R u70 Z1124 70) 85),(R (R Z4660 u48 48) u56 56),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 Z1895 101),Z5473,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,Z6853,Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3814,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1371 27),(R Z4836 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2220 u108 108),(R Z5857 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7375 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z4096 u48 48),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1519,(R Z4987 u56 56),Z1519,Z1519⟩,⟨Z2418,Z6456,Z2418,Z2418⟩,⟨Z3174,Z7641,Z3174,Z3174⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4355 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1642,(R Z5320 u48 48),Z1642,Z1642⟩,⟨Z2630,(R Z6618 u104 104),Z2630,Z2630⟩,⟨Z3306,Z7724,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3642,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1178 85),(R Z4720 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1969 37),(R Z5636 u48 48),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2827 u56 56),Z6877,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3862,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R (R Z4859 u8 8) u36 36),Z1394,Z1394⟩,⟨(R u37 Z2290 37),Z5986,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2977 121),Z7433,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,Z4168,Z724,Z724⟩,⟨Z1537,(R Z5063 u36 36),Z1537,Z1537⟩,⟨(R Z2485 u104 104),Z6496,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3200,Z7659,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z967 91),Z4452,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5361,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2674,(R Z6771 u104 104),Z2674,Z2674⟩,⟨Z3352,(R Z7745 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3694,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4762 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2076 57),(R Z5747 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2855,Z7333,Z2855,Z2855⟩⟩,⟨⟨(R u44 Z585 44),Z3890,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1427 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6014,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3052,Z7451,Z3052,Z3052⟩⟩,⟨⟨(R u71 Z770 71),Z4256,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1554 27),(R Z5105 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u18 Z2557 18),Z6532,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3234,Z7682,Z3234,Z3234⟩⟩,⟨⟨Z1006,(R Z4528 u48 48),Z1006,Z1006⟩,⟨(R Z1786 u36 36),(R Z5386 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2691,Z6792,Z2691,Z2691⟩,⟨Z3470,(R Z7771 u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R Z7805 u104 104),(R u1 Z18 1)⟩,⟨(R u85 Z1086 85),Z4616,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u37 Z1879 37),(R Z5436 u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z6839,Z2753,Z2753⟩⟩,⟨⟨(R u71 (R u70 Z381 70) 71),Z3783,(R u71 (R u70 Z381 70) 71),(R u71 (R u70 Z381 70) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4798 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R Z5828 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7359,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4032 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1505,Z4944,Z1505,Z1505⟩,⟨Z2381,Z6315,Z2381,Z2381⟩,⟨(R u121 Z3142 121),Z7481,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z817,Z4303,Z817,Z817⟩,⟨Z1614,(R Z5156 u36 36),Z1614,Z1614⟩,⟨Z2600,Z6590,Z2600,Z2600⟩,⟨Z3291,Z7704,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z7840,(R u1 Z104 1)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z4676,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u101 Z1901 101),(R Z5488 u48 48),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R Z6858 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z488 74),Z3823,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1380 91),(R (R Z4842 u8 8) u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2227 44),(R Z5870 u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2949 57),Z7389,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4112,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1524,(R Z5005 u48 48),Z1524,Z1524⟩,⟨Z2429,(R Z6464 u104 104),Z2429,Z2429⟩,⟨Z3180,Z7646,Z3180,Z3180⟩⟩,⟨⟨(R u18 Z898 18),Z4368,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1651,Z5325,Z1651,Z1651⟩,⟨Z2642,(R Z6626 u104 104),Z2642,Z2642⟩,⟨Z3310,Z7729,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3649,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1187 85),(R Z4738 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1996 101),Z5693,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2833,Z6882,Z2833,Z2833⟩⟩,⟨⟨(R u91 Z546 91),Z3873,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z5990,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z7438,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z737,Z4183,Z737,Z737⟩,⟨Z1541,Z5075,Z1541,Z1541⟩,⟨(R u57 Z2493 57),(R Z6504 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3205,(R Z7664 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z977 91),Z4468,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5365,Z1712,Z1712⟩,⟨Z2678,Z6776,Z2678,Z2678⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3729,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1232,(R Z4767 u8 8),Z1232,Z1232⟩,⟨(R u121 Z2106 121),(R Z5766 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2886,Z7338,Z2886,Z2886⟩⟩,⟨⟨(R u74 Z602 74),(R Z3980 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1447,(R (R Z4894 u8 8) u56 56),Z1447,Z1447⟩,⟨(R (R Z2355 u38 38) u48 48),Z6020,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R Z3099 u108 108),Z7456,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z780,Z4265,Z780,Z780⟩,⟨(R u27 Z1564 27),(R Z5128 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2562,(R Z6538 u104 104),Z2562,Z2562⟩,⟨Z3245,Z7686,Z3245,Z3245⟩⟩,⟨⟨Z1032,Z4544,Z1032,Z1032⟩,⟨Z1791,(R Z5397 u48 48),Z1791,Z1791⟩,⟨Z2697,(R Z6821 u104 104),Z2697,Z2697⟩,⟨Z3475,(R Z7775 u104 104),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,Z7786,(R u1 Z4 1)⟩,⟨(R Z1039 u82 82),(R (R Z4564 u36 36) u48 48),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1817,(R Z5404 u56 56),Z1817,Z1817⟩,⟨(R u37 Z2714 37),Z6827,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3747,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1238,(R Z4784 u8 8),Z1238,Z1238⟩,⟨(R u44 Z2128 44),(R Z5776 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2896,Z7344,Z2896,Z2896⟩⟩,⟨⟨Z618,(R Z4000 u8 8),Z618,Z618⟩,⟨(R u85 Z1475 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2366,Z6236,Z2366,Z2366⟩,⟨Z3105,(R Z7462 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4272,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1580 91),Z5136,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2579,Z6554,Z2579,Z2579⟩,⟨Z3262,Z7692,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7810 u104 104),(R u65 Z32 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4640,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1886 37),(R Z5454 u36 36),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6845,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z390 70),Z3794,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4815 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2179 44),(R (R Z5847 u48 48) u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2938 121),Z7367,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z675,(R Z4044 u8 8),Z675,Z675⟩,⟨Z1510,Z4958,Z1510,Z1510⟩,⟨(R Z2403 u48 48),Z6336,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3155,Z7633,Z3155,Z3155⟩⟩,⟨⟨Z822,Z4320,Z822,Z822⟩,⟨Z1623,Z5190,Z1623,Z1623⟩,⟨Z2618,Z6599,Z2618,Z2618⟩,⟨Z3298,(R Z7710 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1148,(R Z4696 u56 56),Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z5529,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2804,Z6869,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3837,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1385 91),(R (R Z4852 u8 8) u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z5970,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u57 Z2954 57),Z7425,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u70 Z711 70),Z4140,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1530,(R Z5029 u48 48),Z1530,Z1530⟩,⟨Z2434,Z6482,Z2434,Z2434⟩,⟨Z3187,Z7651,Z3187,Z3187⟩⟩,⟨⟨(R u18 Z908 18),Z4412,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1657,Z5349,Z1657,Z1657⟩,⟨Z2649,Z6680,Z2649,Z2649⟩,⟨Z3316,Z7736,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z184,Z3666,Z184,Z184⟩,⟨Z1201,(R (R Z4747 u8 8) u56 56),Z1201,Z1201⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z5721 u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2840,(R Z7299 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z557 91),Z3879,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),(R (R Z4876 u8 8) u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z5996,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7443,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4216 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1546,Z5082,Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6522,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3210,Z7675,Z3210,Z3210⟩⟩,⟨⟨(R u18 Z990 18),(R Z4500 u56 56),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1752,Z5372,Z1752,Z1752⟩,⟨Z2684,Z6784,Z2684,Z2684⟩,⟨Z3449,Z7760,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7791,(R u1 Z9 1)⟩,⟨(R u85 Z1070 85),(R Z4580 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1860,(R Z5412 u56 56),Z1860,Z1860⟩,⟨(R u101 Z2734 101),(R Z6831 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u71 Z335 71),Z3753,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1243,(R (R Z4789 u8 8) u36 36),Z1243,Z1243⟩,⟨(R u74 Z2150 74),(R Z5789 u48 48),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2909 u104 104),Z7350,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z642,(R (R Z4012 u8 8) u36 36),Z642,Z642⟩,⟨(R u85 Z1493 85),Z4906,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,Z6304,Z2371,Z2371⟩,⟨(R u57 Z3116 57),(R Z7466 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z809,(R Z4288 u48 48),Z809,Z809⟩,⟨(R u91 Z1590 91),Z5143,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u82 82),Z6559,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3268,Z7696,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R Z7814 u104 104),(R u1 Z39 1)⟩,⟨Z1110,(R Z4656 u48 48),Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R (R Z5466 u36 36) u48 48),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z6850,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z417 1),Z3810,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u74 Z1352 74),(R Z4830 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2211,Z5854,Z2211,Z2211⟩,⟨(R u121 Z2942 121),(R Z7372 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4072,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1515,Z4982,Z1515,Z1515⟩,⟨Z2412,Z6453,Z2412,Z2412⟩,⟨Z3167,Z7638,Z3167,Z3167⟩⟩,⟨⟨Z828,Z4348,Z828,Z828⟩,⟨Z1629,(R Z5269 u36 36),Z1629,Z1629⟩,⟨Z2623,(R Z6610 u104 104),Z2623,Z2623⟩,⟨Z3302,Z7721,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u7 7),(R Z4711 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1959 37),(R Z5601 u48 48),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2819,Z6874,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3859,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1390 91),(R Z4856 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z5983,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),Z7430,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4160,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1534,Z5057,Z1534,Z1534⟩,⟨Z2477,Z6490,Z2477,Z2477⟩,⟨Z3196,Z7656,Z3196,Z3196⟩⟩,⟨⟨(R u27 Z945 27),Z4436,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5356 u48 48),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6768,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3339,(R Z7742 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3690,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1212,(R Z4757 u8 8),Z1212,Z1212⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z5735 u48 48),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2850,Z7304,Z2850,Z2850⟩⟩,⟨⟨(R u44 Z572 44),Z3883,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1424 91),(R (R Z4886 u8 8) u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7448,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4244,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1550,(R Z5092 u36 36),Z1550,Z1550⟩,⟨(R u18 Z2551 18),Z6529,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3225,Z7679,Z3225,Z3225⟩⟩,⟨⟨(R u18 Z1002 18),(R Z4516 u36 36),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z1763 u66 66),(R (R Z5378 u36 36) u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2688,Z6789,Z2688,Z2688⟩,⟨Z3463,Z7766,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7796,(R u1 Z15 1)⟩,⟨(R u85 Z1077 85),Z4604,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5417,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6836,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3775,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1247,(R (R Z4795 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u74 Z2162 74),(R Z5817 u48 48),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2929 57),Z7356,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,(R (R Z4023 u8 8) u48 48),Z656,Z656⟩,⟨Z1502,Z4937,Z1502,Z1502⟩,⟨Z2378,Z6312,Z2378,Z2378⟩,⟨(R u121 Z3136 121),Z7477,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z813,(R Z4299 u56 56),Z813,Z813⟩,⟨(R u91 Z1597 91),(R Z5151 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u82 82),(R Z6572 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R Z3286 u56 56),Z7701,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3599,Z7834,(R u1 Z91 1)⟩,⟨(R u85 Z1125 85),(R Z4664 u48 48),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),Z5478,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,Z6854,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),(R Z4837 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),(R Z5858 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2946,(R Z7376 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z703 74),Z4100,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1520,Z4988,Z1520,Z1520⟩,⟨Z2421,Z6458,Z2421,Z2421⟩,⟨Z3175,Z7642,Z3175,Z3175⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4356 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1646,Z5321,Z1646,Z1646⟩,⟨Z2632,(R Z6620 u104 104),Z2632,Z2632⟩,⟨Z3307,Z7725,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3644,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u71 Z1180 71),Z4724,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1970 37),(R Z5656 u48 48),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),Z6878,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z5987,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),Z7434,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z725,(R Z4175 u56 56),Z725,Z725⟩,⟨Z1538,(R Z5066 u48 48),Z1538,Z1538⟩,⟨(R (R Z2486 u104 104) u108 108),Z6498,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3201,(R Z7661 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z970 91),(R Z4456 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5362,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,Z6773,Z2675,Z2675⟩,⟨Z3353,(R Z7746 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3696,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4764 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R Z5748 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,Z7334,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z592 74),Z3891,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1428 91),(R Z4891 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6017,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u44 Z3069 44),Z7452,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z773,Z4261,Z773,Z773⟩,⟨(R u27 Z1558 27),Z5116,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u18 Z2559 18),Z6534,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3236,Z7683,Z3236,Z3236⟩⟩,⟨⟨Z1008,Z4532,Z1008,Z1008⟩,⟨(R Z1787 u36 36),Z5387,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2692,Z6818,Z2692,Z2692⟩,⟨Z3471,(R Z7772 u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7806 u104 104),(R u65 Z25 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4624 u48 48),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z5441,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,(R Z6840 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u70 Z382 70) 71),Z3784,(R u71 (R u70 Z382 70) 71),(R u71 (R u70 Z382 70) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2171 44),Z5829,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2933 121),Z7361,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4033 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1506,(R Z4945 u48 48),Z1506,Z1506⟩,⟨Z2382,Z6316,Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7483,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z818,Z4304,Z818,Z818⟩,⟨Z1615,(R Z5165 u48 48),Z1615,Z1615⟩,⟨Z2604,Z6592,Z2604,Z2604⟩,⟨Z3292,(R Z7706 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,Z7843,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1135 70),(R Z4680 u56 56),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5490 u48 48) u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2800,(R Z6859 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z497 74),Z3824,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1381 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2233 44),(R Z5871 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),Z7392,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,Z4116,Z707,Z707⟩,⟨Z1526,(R Z5008 u56 56),Z1526,Z1526⟩,⟨Z2430,Z6470,Z2430,Z2430⟩,⟨Z3181,Z7647,Z3181,Z3181⟩⟩,⟨⟨(R u18 Z901 18),Z4380,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1653,Z5340,Z1653,Z1653⟩,⟨Z2644,(R Z6628 u104 104),Z2644,Z2644⟩,⟨Z3311,Z7731,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z172,Z3651,Z172,Z172⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4740 u8 8),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5700,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2834,Z7295,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z548 91),Z3874,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z5991,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z7439,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z747,Z4184,Z747,Z747⟩,⟨Z1542,Z5076,Z1542,Z1542⟩,⟨(R u57 Z2499 57),Z6510,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3206,(R Z7665 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z980 91),Z4472,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5366 u48 48),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2679,Z6777,Z2679,Z2679⟩,⟨Z3441,Z7756,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3742,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1234,(R Z4771 u8 8),Z1234,Z1234⟩,⟨Z2112,(R (R (R Z5770 u36 36) u48 48) u56 56),Z2112,Z2112⟩,⟨Z2887,Z7339,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z603 74),(R Z3984 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1457,(R Z4895 u8 8),Z1457,Z1457⟩,⟨Z2356,Z6022,Z2356,Z2356⟩,⟨Z3100,Z7457,Z3100,Z3100⟩⟩,⟨⟨Z783,Z4267,Z783,Z783⟩,⟨(R u27 Z1565 27),Z5130,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,(R Z6539 u104 104),Z2568,Z2568⟩,⟨Z3246,Z7687,Z3246,Z3246⟩⟩,⟨⟨Z1035,Z4548,Z1035,Z1035⟩,⟨Z1812,(R (R Z5399 u48 48) u56 56),Z1812,Z1812⟩,⟨Z2699,Z6823,Z2699,Z2699⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,Z7787,(R u1 Z5 1)⟩,⟨Z1040,(R Z4568 u36 36),Z1040,Z1040⟩,⟨Z1847,(R Z5408 u56 56),Z1847,Z1847⟩,⟨(R Z2722 u21 21),Z6828,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u71 Z331 71),Z3749,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1240,(R Z4786 u8 8),Z1240,Z1240⟩,⟨(R u44 Z2129 44),(R Z5777 u36 36),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2898,(R Z7345 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z621,(R Z4004 u8 8),Z621,Z621⟩,⟨(R u85 Z1481 85),(R Z4901 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,Z6246,Z2367,Z2367⟩,⟨(R u57 Z3106 57),(R Z7463 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4276 u36 36),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u91 Z1584 91),Z5137,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,Z6556,Z2581,Z2581⟩,⟨Z3263,Z7693,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7811 u104 104),(R u65 Z33 65)⟩,⟨Z1095,Z4644,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5457 u48 48),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2778 u38 38),Z6846,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 Z391 70),Z3795,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1307,(R Z4827 u8 8),Z1307,Z1307⟩,⟨Z2181,(R (R Z5848 u48 48) u56 56),Z2181,Z2181⟩,⟨(R u121 Z2939 121),Z7368,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,(R Z4048 u8 8),Z681,Z681⟩,⟨Z1511,(R Z4959 u48 48),Z1511,Z1511⟩,⟨(R Z2404 u48 48),Z6340,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3158,Z7634,Z3158,Z3158⟩⟩,⟨⟨Z823,Z4328,Z823,Z823⟩,⟨Z1626,(R Z5201 u48 48),Z1626,Z1626⟩,⟨Z2619,Z6600,Z2619,Z2619⟩,⟨Z3299,(R Z7711 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1157,Z4700,Z1157,Z1157⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5587,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2805,Z6870,Z2805,Z2805⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3841,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1387 91),(R Z4853 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z5972,Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R Z7426 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u70 Z712 70),Z4148,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1531,(R Z5032 u56 56),Z1531,Z1531⟩,⟨Z2464,Z6483,Z2464,Z2464⟩,⟨Z3192,(R Z7652 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u18 Z909 18),Z4416,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1658,Z5350,Z1658,Z1658⟩,⟨Z2651,Z6704,Z2651,Z2651⟩,⟨Z3317,Z7737,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z185,Z3668,Z185,Z185⟩,⟨Z1202,(R Z4751 u8 8),Z1202,Z1202⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5725 u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2841,Z7301,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),Z3880,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),(R Z5998 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7444,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z758 71),Z4224,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1547,(R Z5084 u56 56),Z1547,Z1547⟩,⟨Z2537,Z6523,Z2537,Z2537⟩,⟨Z3211,Z7676,Z3211,Z3211⟩⟩,⟨⟨Z995,Z4504,Z995,Z995⟩,⟨Z1759,(R (R Z5375 u36 36) u48 48),Z1759,Z1759⟩,⟨Z2685,(R Z6785 u104 104),Z2685,Z2685⟩,⟨Z3456,Z7761,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3548,Z7792,(R u1 Z10 1)⟩,⟨(R u85 Z1072 85),(R Z4584 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5413 u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6833,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3754,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1244,(R (R Z4792 u8 8) u48 48),Z1244,Z1244⟩,⟨(R u74 Z2152 74),(R Z5792 u56 56),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2910 u104 104),Z7352,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z643,(R Z4016 u8 8),Z643,Z643⟩,⟨Z1496,Z4910,Z1496,Z1496⟩,⟨Z2374,Z6309,Z2374,Z2374⟩,⟨(R u57 Z3117 57),(R Z7467 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z810,Z4292,Z810,Z810⟩,⟨(R u91 Z1591 91),(R Z5144 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u82 82),Z6560,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3271,(R Z7697 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3595,(R Z7815 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1113 18),(R (R Z4657 u48 48) u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1892 101),(R Z5468 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,Z6851,Z2788,Z2788⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3811,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1355 u82 82),(R (R Z4834 u8 8) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2217 u108 108),Z5855,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7373 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u70 Z699 70),Z4080,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1516,Z4983,Z1516,Z1516⟩,⟨Z2414,Z6454,Z2414,Z2414⟩,⟨Z3172,Z7639,Z3172,Z3172⟩⟩,⟨⟨Z829,Z4352,Z829,Z829⟩,⟨Z1640,(R (R Z5294 u48 48) u56 56),Z1640,Z1640⟩,⟨Z2626,(R Z6612 u104 104),Z2626,Z2626⟩,⟨Z3304,Z7722,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z4712 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u37 Z1960 37),Z5606,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,Z6875,Z2821,Z2821⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R u91 Z1392 91),(R Z4857 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z5984,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),Z7431,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4163 u48 48),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1535,Z5058,Z1535,Z1535⟩,⟨(R (R Z2482 u104 104) u108 108),Z6492,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3198,Z7657,Z3198,Z3198⟩⟩,⟨⟨(R u27 Z954 27),(R Z4444 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5359 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6769,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3341,(R Z7743 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3691,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4758 u8 8) u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z5736 u48 48),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2853,Z7305,Z2853,Z2853⟩⟩,⟨⟨(R u44 Z583 44),Z3886,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),(R (R Z4887 u8 8) u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2339,Z6008,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7449,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4248,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1552,(R Z5095 u48 48),Z1552,Z1552⟩,⟨Z2553,Z6530,Z2553,Z2553⟩,⟨Z3232,Z7680,Z3232,Z3232⟩⟩,⟨⟨(R u18 Z1003 18),Z4520,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1765,(R Z5379 u36 36),Z1765,Z1765⟩,⟨Z2689,Z6790,Z2689,Z2689⟩,⟨Z3465,Z7767,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7803 u104 104),(R u1 Z16 1)⟩,⟨(R u85 Z1079 85),(R Z4608 u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5431,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6837,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3776,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4796 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2163 74),(R (R Z5819 u48 48) u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2930 121),Z7357,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,(R (R Z4024 u8 8) u48 48),Z660,Z660⟩,⟨Z1503,(R Z4942 u36 36),Z1503,Z1503⟩,⟨Z2379,Z6313,Z2379,Z2379⟩,⟨(R u121 Z3137 121),Z7479,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z815,(R Z4300 u56 56),Z815,Z815⟩,⟨(R u91 Z1598 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6578,Z2594,Z2594⟩,⟨(R (R Z3288 u48 48) u56 56),Z7702,(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,Z7835,(R u1 Z92 1)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R Z4668 u48 48),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u101 Z1898 101),(R Z5481 u48 48),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2795,Z6855,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),(R Z4838 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,(R Z5863 u56 56),Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7384,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4104,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1521,Z4990,Z1521,Z1521⟩,⟨Z2424,Z6460,Z2424,Z2424⟩,⟨Z3178,Z7643,Z3178,Z3178⟩⟩,⟨⟨(R u18 Z894 18),Z4360,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1648,Z5322,Z1648,Z1648⟩,⟨Z2639,(R Z6622 u104 104),Z2639,Z2639⟩,⟨Z3308,Z7726,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3645,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u71 Z1184 71),Z4728,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1972 37),Z5661,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2830 u56 56),Z6879,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3866,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),Z5988,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2979 121),Z7435,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z727,(R Z4176 u56 56),Z727,Z727⟩,⟨Z1539,(R Z5069 u56 56),Z1539,Z1539⟩,⟨(R (R Z2487 u104 104) u108 108),Z6500,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3202,(R Z7662 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5363 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2676,Z6774,Z2676,Z2676⟩,⟨Z3355,(R Z7747 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3726,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1229,(R Z4765 u8 8),Z1229,Z1229⟩,⟨(R u121 Z2096 121),(R Z5749 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,(R Z7335 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z593 74),(R Z3934 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1429 91),(R Z4892 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6018,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3074,(R Z7453 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z777,Z4263,Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z5120 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u18 Z2560 18),Z6536,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3239,Z7684,Z3239,Z3239⟩⟩,⟨⟨Z1021,Z4536,Z1021,Z1021⟩,⟨(R Z1788 u36 36),(R Z5393 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2693,Z6819,Z2693,Z2693⟩,⟨Z3472,(R Z7773 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7807 u104 104),(R u65 Z26 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4628,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5443,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2771,Z6842,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z384 71),Z3786,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4802 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2172 44),(R Z5832 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2934 121),(R Z7362 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4035 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,(R Z4948 u56 56),Z1507,Z1507⟩,⟨Z2394,(R Z6318 u104 104),Z2394,Z2394⟩,⟨(R u121 Z3144 121),Z7484,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z819,Z4308,Z819,Z819⟩,⟨Z1620,(R Z5177 u48 48),Z1620,Z1620⟩,⟨Z2606,Z6594,Z2606,Z2606⟩,⟨Z3293,(R Z7707 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7846,(R u65 Z116 65)⟩,⟨Z1136,Z4684,Z1136,Z1136⟩,⟨(R u101 Z1936 101),(R Z5491 u48 48),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2801,(R Z6860 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z498 74),Z3830,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1382 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2239 44),Z5942,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2951 57),Z7393,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z4120,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1527,Z5010,Z1527,Z1527⟩,⟨Z2431,Z6472,Z2431,Z2431⟩,⟨Z3183,Z7648,Z3183,Z3183⟩⟩,⟨⟨(R u18 Z904 18),(R Z4384 u36 36),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1654,Z5341,Z1654,Z1654⟩,⟨Z2645,Z6662,Z2645,Z2645⟩,⟨Z3312,Z7732,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z173,Z3661,Z173,Z173⟩,⟨(R u85 (R u71 Z1190 71) 85),(R (R Z4741 u8 8) u36 36),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u101 Z1998 101),(R (R Z5710 u36 36) u48 48),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2836,Z7296,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z550 91),Z3875,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z5992,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7440,Z2998,Z2998⟩⟩,⟨⟨(R Z749 u7 7),Z4188,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1543,Z5077,Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z6512,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3207,(R Z7666 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z982 91),(R Z4476 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5369 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2680,Z6781,Z2680,Z2680⟩,⟨Z3443,Z7757,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z3743,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1235,(R Z4776 u8 8),Z1235,Z1235⟩,⟨Z2117,(R (R Z5773 u36 36) u48 48),Z2117,Z2117⟩,⟨Z2889,Z7340,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z605 74),(R Z3988 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1469 u21 21),(R Z4896 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2358,Z6233,Z2358,Z2358⟩,⟨(R Z3101 u108 108),Z7458,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z789,Z4268,Z789,Z789⟩,⟨(R u27 Z1566 27),(R Z5131 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2570,(R Z6540 u104 104),Z2570,Z2570⟩,⟨Z3258,Z7688,Z3258,Z3258⟩⟩,⟨⟨(R Z1036 u82 82),Z4552,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1813,(R Z5400 u48 48),Z1813,Z1813⟩,⟨Z2700,Z6824,Z2700,Z2700⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,Z7788,(R u1 Z6 1)⟩,⟨(R Z1041 u82 82),(R Z4572 u36 36),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1848,Z5410,Z1848,Z1848⟩,⟨(R u101 Z2729 101),Z6829,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u71 Z332 71),Z3750,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1241,(R Z4787 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2131 44),(R Z5780 u36 36),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2903,Z7347,Z2903,Z2903⟩⟩,⟨⟨Z639,(R Z4005 u8 8),Z639,Z639⟩,⟨Z1483,(R Z4902 u8 8),Z1483,Z1483⟩,⟨Z2368,Z6256,Z2368,Z2368⟩,⟨(R u57 Z3110 57),(R Z7464 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4280,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u91 Z1585 91),Z5140,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6557,Z2584,Z2584⟩,⟨Z3264,Z7694,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3591,(R Z7812 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u18 Z1106 18),Z4648,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1889 101),(R Z5460 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6847,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z393 70),Z3799,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1330 u10 10),(R (R Z4828 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2207,(R (R Z5849 u48 48) u56 56),Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7369,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z687,Z4052,Z687,Z687⟩,⟨Z1512,Z4963,Z1512,Z1512⟩,⟨(R Z2406 u48 48),Z6450,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3160,(R Z7635 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z824,(R Z4332 u36 36),Z824,Z824⟩,⟨Z1627,(R Z5237 u36 36),Z1627,Z1627⟩,⟨Z2620,(R Z6606 u104 104),Z2620,Z2620⟩,⟨Z3300,Z7719,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1169 u7 7) u21 21),Z4704,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z5591 u48 48),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2806,Z6871,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3854,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1388 91),(R Z4854 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z5981,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),Z7428,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z713,(R Z4152 u36 36),Z713,Z713⟩,⟨Z1532,(R (R Z5038 u48 48) u56 56),Z1532,Z1532⟩,⟨Z2465,Z6484,Z2465,Z2465⟩,⟨Z3193,Z7654,Z3193,Z3193⟩⟩,⟨⟨Z936,Z4428,Z936,Z936⟩,⟨Z1659,Z5351,Z1659,Z1659⟩,⟨Z2656,Z6764,Z2656,Z2656⟩,⟨Z3326,Z7738,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3670,Z186,Z186⟩,⟨Z1203,(R Z4752 u8 8),Z1203,Z1203⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5728 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2843,Z7302,Z2843,Z2843⟩⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,⟨(R u91 Z1422 91),(R (R Z4883 u8 8) u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R Z5999 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7445 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4228 u48 48),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1548,Z5085,Z1548,Z1548⟩,⟨Z2541,Z6524,Z2541,Z2541⟩,⟨Z3219,Z7677,Z3219,Z3219⟩⟩,⟨⟨(R u18 Z1000 18),Z4508,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R Z1760 u66 66),(R Z5376 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2686,Z6787,Z2686,Z2686⟩,⟨Z3458,Z7763,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z7794,(R u1 Z11 1)⟩,⟨(R u85 Z1073 85),(R Z4588 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5415,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u101 Z2738 101),Z6834,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3756,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1245,(R Z4793 u8 8),Z1245,Z1245⟩,⟨Z2160,(R (R Z5798 u48 48) u56 56),Z2160,Z2160⟩,⟨(R Z2911 u104 104),Z7353,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z644,(R Z4020 u8 8),Z644,Z644⟩,⟨Z1500,(R Z4911 u36 36),Z1500,Z1500⟩,⟨Z2376,Z6310,Z2376,Z2376⟩,⟨(R u57 Z3118 57),Z7475,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z811,Z4296,Z811,Z811⟩,⟨(R u91 Z1592 91),Z5145,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u82 82),Z6564,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3277,Z7699,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R Z7816 u104 104),Z88⟩,⟨(R u85 Z1123 85),(R (R Z4659 u48 48) u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1894 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,Z6852,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3813,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1363 27),(R Z4835 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2219 u108 108),Z5856,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7374 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z701,(R Z4084 u36 36),Z701,Z701⟩,⟨Z1518,(R Z4984 u48 48),Z1518,Z1518⟩,⟨Z2415,Z6455,Z2415,Z2415⟩,⟨Z3173,Z7640,Z3173,Z3173⟩⟩,⟨⟨Z830,(R Z4353 u56 56),Z830,Z830⟩,⟨Z1641,Z5316,Z1641,Z1641⟩,⟨Z2627,(R Z6614 u104 104),Z2627,Z2627⟩,⟨Z3305,Z7723,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4716 u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u37 Z1961 37),(R Z5608 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6876,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z518 27),Z3861,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z4858 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2287 37),Z5985,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2976 121),Z7432,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4164 u48 48),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1536,Z5061,Z1536,Z1536⟩,⟨(R (R Z2483 u104 104) u108 108),Z6494,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3199,Z7658,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z964 91),Z4448,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5360,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6770,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3351,(R Z7744 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3692,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4761 u8 8) u48 48),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z5743 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,Z7332,Z2854,Z2854⟩⟩,⟨⟨(R u44 Z584 44),Z3888,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1426 91),(R (R Z4888 u8 8) u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z6012,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7450,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4252,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1553,(R Z5098 u56 56),Z1553,Z1553⟩,⟨(R u18 Z2554 18),Z6531,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3233,Z7681,Z3233,Z3233⟩⟩,⟨⟨(R u18 Z1005 18),Z4524,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1782,Z5382,Z1782,Z1782⟩,⟨Z2690,Z6791,Z2690,Z2690⟩,⟨Z3469,(R Z7770 u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R Z7804 u104 104),(R u1 Z17 1)⟩,⟨(R u85 Z1081 85),Z4612,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1878 37),Z5432,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6838,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u71 (R u70 Z380 70) 71),Z3780,(R u71 (R u70 Z380 70) 71),(R u71 (R u70 Z380 70) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4797 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2164 u108 108),(R Z5820 u48 48),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2931 121),Z7358,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4028 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,Z4943,Z1504,Z1504⟩,⟨Z2380,Z6314,Z2380,Z2380⟩,⟨(R u121 Z3138 121),Z7480,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z816,Z4301,Z816,Z816⟩,⟨Z1606,(R Z5154 u36 36),Z1606,Z1606⟩,⟨Z2597,Z6580,Z2597,Z2597⟩,⟨(R (R Z3290 u48 48) u56 56),Z7703,(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,Z7837,(R u1 Z103 1)⟩,⟨(R u85 Z1130 85),(R Z4672 u48 48),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1899 101),Z5485,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,(R Z6857 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z486 74),Z3822,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1379 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2226 44),(R Z5869 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2948 57),Z7385,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4108 u56 56),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1522,Z4991,Z1522,Z1522⟩,⟨Z2427,(R Z6462 u104 104),Z2427,Z2427⟩,⟨Z3179,(R Z7644 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u18 Z896 18),Z4364,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1650,(R Z5323 u56 56),Z1650,Z1650⟩,⟨Z2641,(R Z6624 u104 104),Z2641,Z2641⟩,⟨Z3309,Z7728,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3647,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4732,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1995 101),(R Z5691 u48 48),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),Z6881,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z5989,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),(R Z7436 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,Z4180,Z728,Z728⟩,⟨Z1540,Z5073,Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R Z6502 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3204,(R Z7663 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z973 91),Z4464,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5364,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,Z6775,Z2677,Z2677⟩,⟨Z3357,Z7754,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3727,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1231,(R Z4766 u8 8),Z1231,Z1231⟩,⟨(R u121 Z2102 121),(R (R Z5761 u36 36) u48 48),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,Z7337,Z2858,Z2858⟩⟩,⟨⟨Z596,(R Z3976 u8 8),Z596,Z596⟩,⟨(R u91 Z1430 91),(R Z4893 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),Z6019,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3096,Z7455,Z3096,Z3096⟩⟩,⟨⟨Z778,Z4264,Z778,Z778⟩,⟨(R u27 Z1560 27),Z5127,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u18 Z2561 18),(R Z6537 u104 104),(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3241,Z7685,Z3241,Z3241⟩⟩,⟨⟨Z1025,(R Z4540 u56 56),Z1025,Z1025⟩,⟨(R Z1789 u36 36),Z5394,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2695,Z6820,Z2695,Z2695⟩,⟨Z3473,(R Z7774 u104 104),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7808 u104 104),(R u65 Z27 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4632,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1883 37),(R Z5447 u48 48),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6843,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z385 71),Z3787,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4807 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2175 44),(R (R Z5839 u48 48) u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2935 121),Z7364,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,(R (R Z4036 u8 8) u56 56),Z671,Z671⟩,⟨Z1508,Z4949,Z1508,Z1508⟩,⟨Z2398,(R Z6319 u104 104),Z2398,Z2398⟩,⟨(R u121 Z3149 121),Z7486,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z820,Z4312,Z820,Z820⟩,⟨Z1621,Z5178,Z1621,Z1621⟩,⟨Z2613,Z6596,Z2613,Z2613⟩,⟨Z3295,(R Z7708 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7850,(R u65 Z117 65)⟩,⟨(R u70 Z1137 70),Z4688,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 Z1937 101),(R Z5495 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2802,(R Z6861 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z501 74),Z3833,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1383 91),(R Z4850 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z5966,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u57 Z2952 57),Z7423,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4125,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1528,(R (R Z5014 u36 36) u48 48),Z1528,Z1528⟩,⟨Z2432,Z6474,Z2432,Z2432⟩,⟨Z3184,Z7649,Z3184,Z3184⟩⟩,⟨⟨(R u18 Z905 18),(R Z4396 u48 48),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1655,(R Z5345 u48 48),Z1655,Z1655⟩,⟨Z2646,Z6664,Z2646,Z2646⟩,⟨Z3313,(R Z7733 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z174,Z3663,Z174,Z174⟩,⟨(R u71 Z1193 71),(R (R Z4744 u8 8) u48 48),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z5713 u36 36) u56 56),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2837,Z7297,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),(R (R Z4869 u8 8) u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z5994,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2999,Z7441,Z2999,Z2999⟩⟩,⟨⟨(R u71 Z752 71),Z4192,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1544,(R Z5078 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2519 121),Z6514,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3208,Z7673,Z3208,Z3208⟩⟩,⟨⟨Z985,Z4480,Z985,Z985⟩,⟨(R (R Z1735 u36 36) u38 38),Z5370,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2681,Z6782,Z2681,Z2681⟩,⟨Z3445,Z7758,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z3745,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z1236,(R (R Z4777 u8 8) u48 48),Z1236,Z1236⟩,⟨(R u44 Z2118 44),(R Z5774 u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2890,Z7342,Z2890,Z2890⟩⟩,⟨⟨Z608,(R Z3991 u8 8),Z608,Z608⟩,⟨Z1470,(R (R Z4898 u8 8) u56 56),Z1470,Z1470⟩,⟨Z2359,Z6234,Z2359,Z2359⟩,⟨(R Z3102 u108 108),Z7459,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z798 u8 8),Z4269,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),Z5132,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,Z6548,Z2573,Z2573⟩,⟨Z3259,(R Z7689 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z1037 u82 82),(R Z4556 u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1814,(R Z5401 u48 48),Z1814,Z1814⟩,⟨(R u37 Z2703 37),Z6825,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35209 ok35209)
