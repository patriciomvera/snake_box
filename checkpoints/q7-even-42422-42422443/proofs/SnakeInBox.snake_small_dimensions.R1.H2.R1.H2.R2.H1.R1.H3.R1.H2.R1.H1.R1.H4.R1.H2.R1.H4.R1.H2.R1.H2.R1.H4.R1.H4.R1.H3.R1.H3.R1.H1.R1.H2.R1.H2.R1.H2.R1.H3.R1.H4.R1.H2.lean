import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s36321 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 6493974574551758274586) (lf 155653)) (node (lf 7046897705) (lf 136347495596039) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1116994970223018042) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 1044959922616074328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3539307) (lf 7674728328156437577760) (lf 1138699)) (node (lf 1450033) (lf 102258474139692) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 8412724217184495861838) (lf 13893165199) (lf 13893165199)) (node (lf 16175177933) (lf 7969849200743446724620) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 139647037456428) (lf 8560280143281303289912) (lf 12013756563)) (node (lf 16711622809) (lf 963865983540707374) (lf 16711622809) (lf 16711622809)) (node (lf 12618104419007622332438) (lf 1022398488668962828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 7305739393590442262542) (lf 1728691) (lf 1728691))) (node (node (lf 6241624077) (lf 963872583764852794) (lf 6241624077) (lf 6241624077)) (node (lf 5570601027) (lf 1144016568389681206) (lf 5570601027) (lf 5570601027)) (node (lf 17114603727) (lf 15234973722) (lf 17114603727) (lf 17114603727)) (node (lf 3416479) (lf 8117423157731438084116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3440975) (lf 7010555466210603302938) (lf 1335435)) (node (lf 3959808043) (lf 1144031961552699399) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 9371972912422530613306) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404873) (lf 5903624713299868942348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79174300680324) (lf 3424633) (lf 8560036937906308562980) (lf 79174300680324)) (node (lf 3959873587) (lf 1026922976333217836) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 1117010363385823316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 7010429358823966933006) (lf 16175194319) (lf 16175194319))) (node (node (lf 117657878806662) (lf 1035923578652311557) (lf 7969885257028256448574) (lf 117657878806662)) (node (lf 105015911276699) (lf 7600977388355065577518) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 15234859020) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 8560181040999756775438) (lf 8121147447) (lf 8121147447))) (node (node (lf 1288063580436086798) (lf 1144016568389681159) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 125907840344261) (lf 1144027563506122806) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1022424878559035428) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 7674539171474529533974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3473751) (lf 108861986488346) (lf 188423)) (node (lf 90673421184014633310388236) (lf 1080989263955099748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 1144026463994544204) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 6936669403027247153164) (lf 909421) (lf 909421))) (node (node (lf 927837190347636870) (lf 3473791) (lf 103365233573926) (lf 927837190347636870)) (node (lf 12416491669) (lf 1035941170838618156) (lf 12416491669) (lf 12416491669)) (node (lf 8265082710607389065360) (lf 1144050653250650196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074449) (lf 82472901722126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805780629) (lf 113258757996598) (lf 8117540278809540624454) (lf 10805780629)) (node (lf 69823216705591) (lf 1080959575597416494) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930377) (lf 1022425976996937748) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 5903651739295679725588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013854883) (lf 1144026464464650316) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1117015860944044086) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 7231871356900223533078) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1106053) (lf 3424613) (lf 6789194540624220913696) (lf 1106053)) (node (lf 97318524510351) (lf 1144046255204073477) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551622) (lf 9150621000632472748108) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958059) (lf 7969741114352389636108) (lf 1958059) (lf 1958059))) (node (node (lf 10805715085) (lf 112159112134700) (lf 8560172052492199690288) (lf 10805715085)) (node (lf 30239992635415) (lf 1080987063388209196) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076821) (lf 9371972933313251541088) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 7231844330904412749838) (lf 958515) (lf 958515))) (node (node (lf 6241394715) (lf 136347495350277) (lf 6241394715) (lf 6241394715)) (node (lf 12819308721) (lf 9371972905825460846638) (lf 12819308721) (lf 12819308721)) (node (lf 6510321749) (lf 1022435872735952918) (lf 6510321749) (lf 6510321749)) (node (lf 208914994659388) (lf 90169885884436) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 127005338427555) (lf 117653516222469) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 8412634134196832010298) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 15235252284) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 103364159832086) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 7231844337501482516506) (lf 286739)) (node (lf 15637749927) (lf 139646433132551) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 8486466146488078221370) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 15235514460) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3441009) (lf 7674737335355692335136) (lf 11476770955)) (node (lf 62125695672361) (lf 117653515976748) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523156041) (lf 9371954909019137376334) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 108861046964236) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981044251920580612) (lf 837765197128482862) (lf 8117423179721670639676) (lf 10182981044251920580612)) (node (lf 34638710399003) (lf 1080959575597170734) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577667287) (lf 1022407284762116108) (lf 16577667287) (lf 16577667287)) (node (lf 8121131109) (lf 7305757407988951777294) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813719) (lf 1008908577555300359) (lf 2214813719) (lf 2214813719)) (node (lf 13624729795) (lf 1008918473160097846) (lf 13624729795) (lf 13624729795)) (node (lf 17114521807) (lf 1022418281220735008) (lf 17114521807) (lf 17114521807)) (node (lf 3178761) (lf 8117504222524730900500) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3244369) (lf 7969822186842263846938) (lf 1597603)) (node (lf 12550791339) (lf 1035951068658057312) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 9372062984415078187066) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 6936642381429482881036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3219847) (lf 8117423166527531106340) (lf 1171471)) (node (lf 1466531) (lf 1144016568389681196) (lf 1466531) (lf 1466531)) (node (lf 132505178595533) (lf 1080987063388209236) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 1116988373152940037) (lf 8117540274411494113342) (lf 3825410071)) (node (lf 855787295844155546) (lf 8412634127599762243630) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287348761) (lf 1022405085873045518) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 8117540248023215046670) (lf 7986798679) (lf 7986798679))) (node (node (lf 270353) (lf 112155823800325) (lf 270353) (lf 270353)) (node (lf 1026932878448541828) (lf 131948912214070) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101206689) (lf 1022413883576811558) (lf 15101206689) (lf 15101206689)) (node (lf 3490077) (lf 6493974572352735019030) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3211609) (lf 118757591285786) (lf 1237127)) (node (lf 26941189349415) (lf 1144039658604183652) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 8855401037858544992332) (lf 130305886822541) (lf 130305886822541)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 8925921287) (lf 108862791794726) (lf 3288473615)) (node (lf 846777896962130068) (lf 123151745450028) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 6789095451536813932558) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563942553) (lf 117653515976709) (lf 118761215164496) (lf 14563942553)) (node (lf 4228309039) (lf 8412679163596036030510) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454570648) (lf 1044959918052671508) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496542763149099064) (lf 7231817312605183361044) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10773348921001831055364) (lf 963883579015348302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 1117018059967332406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1044959919931719728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3359079) (lf 7010591498306157215776) (lf 1646727)) (node (lf 131404458762415) (lf 1144050653720461432) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300615) (lf 9372062994310682837068) (lf 114912858300615) (lf 114912858300615)) (node (lf 1071986468854513834) (lf 7674638245168773726220) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14027071633) (lf 117653515894789) (lf 114361021104176) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 1080989262411497516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 9150666047623862812768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811059) (lf 87970459942926) (lf 811059) (lf 811059))) (node (node (lf 4093861901) (lf 139646903238710) (lf 4093861901) (lf 4093861901)) (node (lf 12685090977) (lf 9150666020136072118318) (lf 12685090977) (lf 12685090977)) (node (lf 794717) (lf 1022405086678351898) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 7010555462912068419604) (lf 2089087) (lf 2089087))) (node (node (lf 1035923583082487942) (lf 123154362794068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 927843783457488954) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 1022425980218163268) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211577) (lf 104463671476246) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 8117288053041151606810) (lf 1204357)) (node (lf 12416589993) (lf 1026938369496236039) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 8412724206189379584058) (lf 1663115) (lf 1663115)) (node (lf 66527500738633) (lf 5682236762817187397644) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3391859) (lf 8117504229121800667168) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 131948911968300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412361) (lf 9150621001731984375886) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 118756651761676) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838675991) (lf 95663149137925) (lf 8117459208518689669180) (lf 5838675991)) (node (lf 11584834534455803985946) (lf 7600896323561772761134) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804250415255) (lf 1022420478901846028) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 7674701296663068655630) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228128791) (lf 1035930177802911802) (lf 4228128791) (lf 4228128791)) (node (lf 55531042021443) (lf 1117004865827602486) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555800609) (lf 1022425977802244128) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 127553281785876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3375445) (lf 103364428267546) (lf 172037)) (node (lf 837765199679471754) (lf 1117015861950873696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 8486430127586663841868) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 6124994649384040972300) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301985295) (lf 3441021) (lf 127554355527716) (lf 5301985295)) (node (lf 12685090995) (lf 1026932871938015276) (lf 12685090995) (lf 12685090995)) (node (lf 123709085556937) (lf 1080989262411497556) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762097385646) (lf 6789077437138304417806) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 7674737355146901635140) (lf 5972893717)) (node (lf 4094124077) (lf 8265069182209072152622) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865689) (lf 1044959917650018318) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 5682272796012252938260) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813465) (lf 1008918475777507404) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 1026938369496236086) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622460577) (lf 1022424878693253158) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473695) (lf 7231844335302459260950) (lf 3473695) (lf 3473695)))) (node (node (node (lf 335877) (lf 3318163) (lf 6789140497428692369440) (lf 335877)) (node (lf 25841409253391) (lf 1080990363466727526) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 8486511192379956658252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 7305631306099873546252) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 95660598984709) (lf 127554489745446) (lf 5435957261)) (node (lf 1098981675118133396) (lf 139646433132588) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14430134467) (lf 9371972927815693402198) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 7674539167076483022862) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 483355) (lf 125351036895237) (lf 127557845188696) (lf 483355)) (node (lf 12819325103) (lf 8412724199592309817390) (lf 12819325103) (lf 12819325103)) (node (lf 1810643) (lf 1022405086409916438) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 6493974571253223391252) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 1035941170838618117) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1144040757645852726) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 1022435875017654328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506479) (lf 8560081966206000955414) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1646725) (lf 3506535) (lf 101165807632416) (lf 1646725)) (node (lf 105015105872015) (lf 927837185984806956) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 1035941170838667342) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 7010591487311040937996) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 125353386082348) (lf 7010609525898806263864) (lf 1812111379)) (node (lf 1405154423445192728) (lf 1144040757645852716) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 102762974726248130400518164) (lf 9372026978707803340900) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 8117315068041846112270) (lf 2007267) (lf 2007267))) (node (node (lf 4093911061) (lf 918836587491065914) (lf 4093911061) (lf 4093911061)) (node (lf 104466222612656) (lf 927843783054671926) (lf 104466222612656) (lf 104466222612656)) (node (lf 761933) (lf 846761398985261082) (lf 761933) (lf 761933)) (node (lf 210015244632126) (lf 7969822183543728963604) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 3288670247) (lf 125353386082388) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 8855364999165921312826) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1022438074980466758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 8117459187627968741398) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 6789149501329412243482) (lf 1204359)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9371954898024021098554) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 7010402336126691033100) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3539315) (lf 118757993938976) (lf 1155085)) (node (lf 16174686377) (lf 927843783054671916) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395921) (lf 9372062995410194464846) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735087) (lf 5682263785514463297550) (lf 8523735087) (lf 8523735087))) (node (node (lf 83573018345606) (lf 963865986829303854) (lf 8117540273311982485564) (lf 83573018345606)) (node (lf 105016045559963) (lf 8412553062806469427246) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430036119) (lf 1022435872064864268) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 7305793436785970806798) (lf 2023543) (lf 2023543))) (node (node (lf 4228079631) (lf 1116994971095728186) (lf 4228079631) (lf 4228079631)) (node (lf 97926090784102505085681668) (lf 1008919572671742006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 1044959918857977888) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162383) (lf 6936669408524805292054) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3490133) (lf 7969849208440028119066) (lf 1220741)) (node (lf 26941055082509) (lf 1035953267547095140) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1026932871938080844) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 7969669056758351577100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3359103) (lf 8117396146029278461990) (lf 783705509597364358)) (node (lf 12013838485) (lf 113255335444524) (lf 12013838485) (lf 12013838485)) (node (lf 132505178579089) (lf 1117019159478976596) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 7305586271203111387150) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 112159112134710) (lf 114362363281476) (lf 10268893333)) (node (lf 1548475) (lf 9371873826633658515502) (lf 1548475) (lf 1548475)) (node (lf 103972048137830297449857048) (lf 792714904921833492) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 7010438369321756573716) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1080976069681348684) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1144031961552699446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 8117288050842128351254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598033) (lf 3490145) (lf 90170691190816) (lf 598033)) (node (lf 91277957943850287122137102) (lf 1144040757645852679) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 7231862344203410636812) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 8925921324) (lf 103365904662576) (lf 9731956877)) (node (lf 34638441930791) (lf 1080981565829988396) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369477) (lf 9372026971011221946454) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 6493974567954688507918) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 102264984453258) (lf 131948911968261) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 9371954891426951331886) (lf 139650796044462) (lf 139650796044462)) (node (lf 1663131) (lf 1022420479572934678) (lf 1663131) (lf 1663131)) (node (lf 1121531562716496056) (lf 7674566191972782178324) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811084653856798556166) (lf 1117005966346223694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 7600977394952135344186) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 1022431477239513148) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 7010609507207108591638) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384601) (lf 3309929) (lf 7674701306558673305632) (lf 1384601)) (node (lf 8781442908838841073806) (lf 1026916379263352876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 8265105228598277226574) (lf 131405666967695) (lf 131405666967695)) (node (lf 893005) (lf 7010609501709550452748) (lf 893005) (lf 893005))) (node (node (lf 14161191059) (lf 136347495268357) (lf 107764488110136) (lf 14161191059)) (node (lf 1515689) (lf 837765192095285294) (lf 1515689) (lf 1515689)) (node (lf 12618104419557713788998) (lf 9372063008604333998182) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 7674638246268285353998) (lf 2023635) (lf 2023635))) (node (node (lf 6241624097) (lf 927843786880041018) (lf 6241624097) (lf 6241624097)) (node (lf 103366442483872) (lf 1026922976333217846) (lf 103366442483872) (lf 103366442483872)) (node (lf 1843407) (lf 1022431474957811738) (lf 1843407) (lf 1843407)) (node (lf 17114718399) (lf 8117414150532183326740) (lf 17114718399) (lf 17114718399))) (node (node (lf 3825541157) (lf 131950321729620) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1008908577555513402) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1022438075651555408) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 118757322850326) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 6789122479731647971354) (lf 548869)) (node (lf 11342766245) (lf 136348502523988) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1144016568389894202) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243913) (lf 14496325720) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3285391) (lf 7969876233336327274528) (lf 1006739467)) (node (lf 62125695688749) (lf 112155286749228) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714383) (lf 8486511193479468286030) (lf 16040714383) (lf 16040714383)) (node (lf 15906676941) (lf 8117423153333391573004) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 95666437537838) (lf 120958627840056) (lf 14161240211)) (node (lf 16711622825) (lf 1008901980485500974) (lf 16711622825) (lf 16711622825)) (node (lf 14564384979) (lf 1022399588180606988) (lf 14564384979) (lf 14564384979)) (node (lf 1108019663920054450) (lf 101164599672846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10478164998020239933452) (lf 963872583899070522) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 13356277955) (lf 927853678659469366) (lf 13356277955) (lf 13356277955)) (node (lf 1761487) (lf 1022407286104293408) (lf 1761487) (lf 1761487)) (node (lf 3514795) (lf 104463537258516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3457359) (lf 8117360110635189665818) (lf 1597579)) (node (lf 3154468875) (lf 1026943869269082208) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947140) (lf 9371981919621785370682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 6051198665889813790732) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918813498284261508) (lf 3449251) (lf 96768029491236) (lf 918813498284261508)) (node (lf 3691405347) (lf 1035930175722176556) (lf 3691405347) (lf 3691405347)) (node (lf 101553901350691461298454544) (lf 1144031961552699476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194287) (lf 7305577264003856629774) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 1035923580733145134) (lf 108864402407486) (lf 1253401)) (node (lf 105015911211163) (lf 918829987132964910) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1022398488803180558) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 108861181181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288063580033433614) (lf 1144016568994218042) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 918844288368394372) (lf 117653516222518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101304993) (lf 1022425978070679588) (lf 15101304993) (lf 15101304993)) (node (lf 3277079) (lf 7969687076654419230742) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3490135) (lf 7969930273233320935450) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1117018060839911524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 7010456379322219577356) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3506559) (lf 8117423167627042734118) (lf 1187857)) (node (lf 16443187365) (lf 1080977167783411756) (lf 16443187365) (lf 16443187365)) (node (lf 8855446076609906966672) (lf 8412724221582542372950) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074417) (lf 5903651735997144842254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393365) (lf 5637586949) (lf 118760544075846) (lf 12416393365)) (node (lf 4228341807) (lf 1116988373153251374) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930329) (lf 1022431474555158548) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164280) (lf 6493947549655459119124) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8338730055520019054755) (lf 1144026464598868044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1144037459110920246) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 1022425978875985968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 7305658333195195957270) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187975) (lf 3457381) (lf 7674638256163890004000) (lf 1187975)) (node (lf 105015240155303) (lf 1144046255673950320) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551566) (lf 9371981929517390020684) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859787) (lf 8560036924712169029644) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 113254932512773) (lf 107763951239216) (lf 11879456909)) (node (lf 34638307581975) (lf 1117015860944044076) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 8855473106447699329120) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 7674566188674247294990) (lf 974947) (lf 974947))) (node (node (lf 1812111373) (lf 136348368306230) (lf 1812111373) (lf 1812111373)) (node (lf 12819308705) (lf 8855473078959908634670) (lf 12819308705) (lf 12819308705)) (node (lf 6510321749) (lf 1022438071759241238) (lf 6510321749) (lf 6510321749)) (node (lf 208914457788476) (lf 6494001592850987663380) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 783718705347707014) (lf 117656670355540) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 8855355991966666555450) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 972881979761164350) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 7674701301061115166742) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 7305631313796454940698) (lf 548883)) (node (lf 11879653541) (lf 139647037456468) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 8855401027962940342330) (lf 1695947) (lf 1695947)) (node (lf 66528037642341) (lf 15570108515) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3457393) (lf 8117459193125526880288) (lf 13624254603)) (node (lf 62125695672337) (lf 123151745204268) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 9150611994532729618510) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 7969930265536739541004) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268876947) (lf 837765197262700590) (lf 104466221613116) (lf 10268876947)) (node (lf 34638576050203) (lf 1116988373153005614) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384919) (lf 1022408384273760268) (lf 14564384919) (lf 14564384919)) (node (lf 8121131093) (lf 7969840194643703595022) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214813711) (lf 1008908580172857402) (lf 2214813711) (lf 2214813711)) (node (lf 14161600707) (lf 1026932871938015286) (lf 14161600707) (lf 14161600707)) (node (lf 139653010866382) (lf 1022420480244023328) (lf 139653010866382) (lf 139653010866382)) (node (lf 3211529) (lf 114359142055956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 101165404979226) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1080987064797626464) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 927853679062138956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 7010429357724455305228) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154255887) (lf 3375485) (lf 108862657576996) (lf 3154255887)) (node (lf 1466515) (lf 112155823800364) (lf 1466515) (lf 1466515)) (node (lf 132505178595529) (lf 1117015860944044116) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 5682272792713718054926) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893719) (lf 1116988374025961518) (lf 118760007204926) (lf 5972893719)) (node (lf 846779546229620890) (lf 9150503890549486485550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426882073) (lf 1022413881966198798) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 118756785979406) (lf 7986798647) (lf 7986798647))) (node (node (lf 794657) (lf 112159112200268) (lf 794657) (lf 794657)) (node (lf 1026932878649892996) (lf 136347495596086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961617) (lf 1022418281623388198) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359007) (lf 6789122477532624715798) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1368199) (lf 3227993) (lf 120956614574106) (lf 1368199)) (node (lf 34637904994343) (lf 1144039658738401380) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 9150548943038434689100) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 6789122472035066576908) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 113258757996549) (lf 114360350015526) (lf 5435957263)) (node (lf 1098981675520901284) (lf 125351037141036) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5839167571) (lf 9371954913417183887446) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 7010456380421731205134) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139161) (lf 117656670355510) (lf 120960238452816) (lf 14564139161)) (node (lf 69823216672815) (lf 8855401021365870575662) (lf 69823216672815) (lf 69823216672815)) (node (lf 1117012018962432152) (lf 9932922900) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456473) (lf 7674539170375017906196) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15369281699) (lf 1008919575289135182) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 1144039658134208566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 15235153968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408175) (lf 6936768487716607623190) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187973) (lf 3408231) (lf 7674674284960909033504) (lf 1187973)) (node (lf 131403519221903) (lf 1144050653854679160) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448523) (lf 963883575726997582) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 8117360102938608271372) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 117656670355500) (lf 118759067680816) (lf 14027202705)) (node (lf 1515577) (lf 1117018059967332396) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9372026976508780085344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 6936714440123032567822) (lf 679987) (lf 679987))) (node (node (lf 6241345549) (lf 139646432886791) (lf 6241345549) (lf 6241345549)) (node (lf 12685025441) (lf 9372026949020989390894) (lf 12685025441) (lf 12685025441)) (node (lf 6241820749) (lf 1022408385213284378) (lf 6241820749) (lf 6241820749)) (node (lf 210015244697710) (lf 8117360107336654782484) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1035923583015338118) (lf 125351037140997) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 8265069188806141919290) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 15235317828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 8117450180428713984022) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 87971265249306) (lf 1335429)) (node (lf 15637815465) (lf 1026938371845161046) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 8486511182484352008250) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 5903597691702104670220) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476885643) (lf 3424627) (lf 114359947362336) (lf 11476885643)) (node (lf 11879702697) (lf 136347495350316) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192783) (lf 9371981930616901648462) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 120955675049996) (lf 7449927759) (lf 7449927759))) (node (node (lf 5838659603) (lf 95666437783598) (lf 108864268189756) (lf 5838659603)) (node (lf 11584825526706189451290) (lf 837765193840148526) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14430134471) (lf 1022421578413490188) (lf 14430134471) (lf 14430134471)) (node (lf 16712114405) (lf 7969849201842958352398) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128783) (lf 1080966174076698682) (lf 4228128783) (lf 4228128783)) (node (lf 55530505183301) (lf 1144026463994478646) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555735073) (lf 1022431475360464928) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 5903651740395191353366) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3391829) (lf 7231979445490303877146) (lf 303109)) (node (lf 26941055131685) (lf 1144037459580928096) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 9371873843126332932172) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 6493929530858903093260) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 8117360117232259432486) (lf 81605370723237347941498886)) (node (lf 12416606373) (lf 1080976068271767596) (lf 12416606373) (lf 12416606373)) (node (lf 132505178579145) (lf 1117018059967332436) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 6936651389728249266190) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 102263507337270) (lf 7969885260326791331908) (lf 3825475609)) (node (lf 4094124077) (lf 8412643134799017001006) (lf 4094124077) (lf 4094124077)) (node (lf 103971162662587912732344344) (lf 15234875406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 5903633724897170210836) (lf 16712130775) (lf 16712130775))) (node (node (lf 15100813457) (lf 1026932874287022156) (lf 15100813457) (lf 15100813457)) (node (lf 47834057990211) (lf 1035945568885194806) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013430876934635680) (lf 1022425978204897318) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490079) (lf 7305631311597431685142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598021) (lf 3375457) (lf 7305649331493499338784) (lf 598021)) (node (lf 34637770711055) (lf 1117019160351539302) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 9150593979034708475980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355938164704931299370) (lf 7674566187574735667212) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 3288604689) (lf 95666437472300) (lf 8117396151526836600880) (lf 3288604689)) (node (lf 1098981675520786580) (lf 1008923970718318636) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14430134419) (lf 8855473100950141190230) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 7969687072256372719630) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3959644179) (lf 125353251864630) (lf 127558113624156) (lf 3959644179)) (node (lf 17114325179) (lf 8486511175887282241582) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 1022408384944848918) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 6789122476433113088020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 56628003282983) (lf 1080977167783411717) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416071) (lf 1117024657037197366) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 15235219512) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 96767089967126) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253521) (lf 3539303) (lf 7010609512704666730528) (lf 1253521)) (node (lf 131404458745999) (lf 95663149137964) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 1080977167783460942) (lf 114912858267791) (lf 114912858267791)) (node (lf 893029) (lf 7969822179145682452492) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 126450682658821) (lf 103366441533496) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 1117024657037197356) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1761367) (lf 9372063007504822370404) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 91268994875406) (lf 2007251) (lf 2007251))) (node (node (lf 6241394709) (lf 918836583665713159) (lf 6241394709) (lf 6241394709)) (node (lf 104466222612640) (lf 102260219002934) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101305037) (lf 1022420479841370138) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884563640382) (lf 8117396136133673811988) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3825541159) (lf 126450682986501) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 9150512904345811009594) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 1044959921408114758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 108861718052886) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 7010510430214329516058) (lf 1335431)) (node (lf 3154485291) (lf 1117010363385823237) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 8486529196882861523002) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404901) (lf 8117206980551277395980) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5167521805) (lf 3252619) (lf 120957017227296) (lf 5167521805)) (node (lf 16174686353) (lf 102260219002924) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1008923970718318676) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 5903624714399380570126) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 1008901982968873006) (lf 118759872987196) (lf 963853893275631750)) (node (lf 103916399648923) (lf 8855274920576303972398) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577650839) (lf 1022438071088152588) (lf 16577650839) (lf 16577650839)) (node (lf 8523817079) (lf 8117450176030667472910) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228046863) (lf 1116994971229945914) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 1026933971449659446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098144) (lf 15235022880) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195157) (lf 7010456384819777716246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3359063) (lf 8117423161029972967450) (lf 1351813)) (node (lf 33538393350157) (lf 1035953267681312868) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 1035940071327039564) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 8117243009348296425484) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927820697673220230) (lf 3383707) (lf 101166210285606) (lf 927820697673220230)) (node (lf 12685090981) (lf 963883575726948396) (lf 12685090981) (lf 12685090981)) (node (lf 132506252353737) (lf 1144040757645852756) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 7674521152677973508110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 112159246352438) (lf 118760409858116) (lf 10805780631)) (node (lf 1564735) (lf 963865983540953134) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 1022413882368851988) (lf 136904298930391) (lf 136904298930391)) (node (lf 1144050661371723990) (lf 7969669061156398088212) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11476967587) (lf 1080976069815566412) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1026943867054456886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 15235072038) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 87970996813846) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3514795) (lf 6789149504627947126816) (lf 598041)) (node (lf 91277957943849737030778894) (lf 1144040758250029158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 9150611993433217990732) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941675) (lf 90169349013516) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 102258474057733) (lf 8117423173124600873008) (lf 10805715087)) (node (lf 34638441930775) (lf 1117010363385823276) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972369429) (lf 9372062999808240975958) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 6789122473134578204686) (lf 974965) (lf 974965))) (node (node (lf 2214813717) (lf 131950321729590) (lf 2214813717) (lf 2214813717)) (node (lf 12819341497) (lf 8486529190285791756334) (lf 12819341497) (lf 12819341497)) (node (lf 120960373571738) (lf 1022421579084578838) (lf 120960373571738) (lf 120960373571738)) (node (lf 1121530463204868280) (lf 7969714097152671875092) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88859811120682653817520134) (lf 1144027563506122757) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 918836584202731578) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1022435875286089788) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 7305757412386998288406) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646745) (lf 3359083) (lf 7969849211738563002400) (lf 1646745)) (node (lf 8781505959783715651726) (lf 1080959575597105196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198023) (lf 8855401038958056620110) (lf 13893198023) (lf 13893198023)) (node (lf 892973) (lf 8117414146134136815628) (lf 892973) (lf 892973))) (node (node (lf 10403111059) (lf 136348368306220) (lf 108863999754296) (lf 10403111059)) (node (lf 1515673) (lf 918829986595913774) (lf 1515673) (lf 1515673)) (node (lf 12618104419557713788950) (lf 9372063014101892137072) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023603) (lf 8117360104038119899150) (lf 2023603) (lf 2023603))) (node (node (lf 4093812749) (lf 102263507550266) (lf 4093812749) (lf 4093812749)) (node (lf 1597507) (lf 1035930175722176566) (lf 1597507) (lf 1597507)) (node (lf 2089185) (lf 1022435873004388378) (lf 2089185) (lf 2089185)) (node (lf 140204243271870) (lf 103364025614356) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7046766629) (lf 131950455947348) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1026922976333430842) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 120956346138646) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 6936696432321592819738) (lf 90119)) (node (lf 11879653543) (lf 139646433132549) (lf 11879653543) (lf 11879653543)) (node (lf 1679563) (lf 8265105217603160948794) (lf 1679563) (lf 1679563)) (node (lf 62129454243881) (lf 15235481688) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3375473) (lf 8117450185926272122912) (lf 9597722763)) (node (lf 62125695688745) (lf 113254932594732) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781587041621250719886) (lf 8855446074954330406990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 131957302001868) (lf 104463000387596) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 7748434236364146507923) (lf 95666571755566) (lf 127555697705016) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1026916379263418414) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 1022401787203895308) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 7010609502809062080526) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998019837231116) (lf 1008908577555300357) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13624713411) (lf 112155823800374) (lf 13624713411) (lf 13624713411)) (node (lf 2089175) (lf 1022408385615937568) (lf 2089175) (lf 2089175)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3490127) (lf 96767358402586) (lf 1335443)) (node (lf 3959775267) (lf 1026943869403299936) (lf 3959775267) (lf 3959775267)) (node (lf 100344237589254090412032012) (lf 9150666026733141884986) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 6493920523659648335884) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112159649513604) (lf 3473785) (lf 8117396144929766834212) (lf 112159649513604)) (node (lf 3691405331) (lf 1080966172666970156) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461164236816) (lf 1026943867054456916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718439) (lf 7969660050658608447502) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 1080959577006932014) (lf 8117504245614475083838) (lf 1677910037)) (node (lf 855787295844221098) (lf 7896125293534955274286) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287348809) (lf 1022399588314824718) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 8117504219226196017166) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 927853678659469317) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 123151745450038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 1044959919126413348) (lf 15101272273) (lf 15101272273)) (node (lf 3293463) (lf 8117261029244364079126) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3539287) (lf 8117504225823265783834) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1117018059967332359) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 8412679180088710447180) (lf 130306960629957) (lf 130306960629957)) (node (lf 893003) (lf 8117261023746805940236) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3539327) (lf 104464745218086) (lf 1140973581)) (node (lf 16443187349) (lf 1117005965339246636) (lf 16443187349) (lf 16443187349)) (node (lf 8855446076609906933904) (lf 8486511197877514797142) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 6125012664882062114830) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 8926167094) (lf 120959567364166) (lf 14563877013)) (node (lf 69823216705583) (lf 1144009971320127534) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867454570696) (lf 1022435872601735188) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466033208) (lf 6936669407425293664276) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 113255335444485) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1035953265466703926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 1022431476434206768) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 7674593214670058078230) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3506533) (lf 8117360113933724549152) (lf 1253511)) (node (lf 97318524477583) (lf 1144046255204073479) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758518798) (lf 9150666036628746534988) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1859755) (lf 6789194529629104635916) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 8926167084) (lf 8560181059691454447664) (lf 14026940557)) (node (lf 93694038668630720082395158) (lf 1144037459110920236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995510293) (lf 9150621011627589025888) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 7969714093854136991758) (lf 974931) (lf 974931))) (node (node (lf 4093861909) (lf 136347495350279) (lf 4093861909) (lf 4093861909)) (node (lf 12819243169) (lf 9150620984139798331438) (lf 12819243169) (lf 12819243169)) (node (lf 6510321741) (lf 1044959918186889238) (lf 6510321741) (lf 6510321741)) (node (lf 1711431637323710524) (lf 6789149498030877360148) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8486285992611741450374) (lf 117656804573268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 9150503897146556252218) (lf 13490512069) (lf 13490512069)) (node (lf 135805726957799) (lf 1044959920871243838) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522871) (lf 7969849206241004863510) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 7674566195271317061658) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1008923973335646294) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 9150548933142830039098) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 15571116136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3482023) (lf 108862389141536) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 125351036895276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 9371972923417646891086) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 8117504218126684389388) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572884127876) (lf 918829990421299246) (lf 8117450201319434911804) (lf 83572884127876)) (node (lf 11584834534455804051498) (lf 1144009971319881774) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804250415303) (lf 1022418279878557708) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 8117414147233648443406) (lf 958565) (lf 958565))) (node (node (lf 4228128795) (lf 1026922978548154426) (lf 4228128795) (lf 4228128795)) (node (lf 8338874188302428700867) (lf 1035940071326974006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1022421579755667488) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 118757188632596) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3342673) (lf 7010609509406131847194) (lf 1089541)) (node (lf 12550758563) (lf 1080987064931844192) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 7896134317226884448332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 8117234002149041668108) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301739535) (lf 3391869) (lf 8560280132286187012132) (lf 5301739535)) (node (lf 12550824099) (lf 963882476215304236) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 1144037459110920276) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 5903633721598635327502) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797333) (lf 1144009971319816197) (lf 120959030493246) (lf 2214797333)) (node (lf 855786745484361882) (lf 9371864819434403758126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 1022420479036063758) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 120955809267726) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830169) (lf 112159246417996) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 139646433132598) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 1022420480646676518) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408159) (lf 6936696430122569564182) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1630343) (lf 3277145) (lf 127553684439066) (lf 1630343)) (node (lf 26941189316623) (lf 1080990361923141637) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 9371909871923351961676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 6936696424625011425292) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 9060384773) (lf 118758396592166) (lf 2214731789)) (node (lf 1098981675520901268) (lf 131948912214060) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 12470386349580669698066) (lf 8486529212276024311894) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 132506789224625) (lf 7231817309306648477710) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 123154228576310) (lf 127557308317776) (lf 7969822190145161576596)) (node (lf 8523341879) (lf 9150548926545760272430) (lf 8523341879) (lf 8523341879)) (node (lf 9150593986187843141784) (lf 15234924564) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 8117261028144852451348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15369314469) (lf 1026933971449659397) (lf 15369314469) (lf 15369314469)) (node (lf 8486466157489704943750) (lf 1080990361923141686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 1022420481854636088) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440943) (lf 7010555464011580047382) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253509) (lf 3424615) (lf 7969822190140798730272) (lf 1253509)) (node (lf 105015105904807) (lf 95661135872044) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 1008919572671791182) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 96766418878476) (lf 7584194661) (lf 7584194661))) (node (node (lf 7674638256168252850316) (lf 123154362794028) (lf 120958090969136) (lf 7674638256168252850316)) (node (lf 66524279136297) (lf 1144039658134208556) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974708232082422267924) (lf 9372063005305799114848) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103079349665842) (lf 90169483231246) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6241624091) (lf 139647037456438) (lf 6241624091) (lf 6241624091)) (node (lf 12416589985) (lf 9372062977818008420398) (lf 12416589985) (lf 12416589985)) (node (lf 6241820749) (lf 1022413882771505178) (lf 6241820749) (lf 6241820749)) (node (lf 1720444884563640382) (lf 96766955749396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1384489) (lf 125353251864660) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 8412643141396086767674) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022431477910601798) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 7674737329858134196246) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 7010501423015074758682) (lf 1597573)) (node (lf 15637881001) (lf 1035945571099918422) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140427) (lf 8855446063959214129210) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807456308923179341512744) (lf 6493893502061884063756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3473779) (lf 8117540257918819696672) (lf 13624369291)) (node (lf 11879702673) (lf 139646432886828) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412305) (lf 9150666037728258162766) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 127552744914956) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838921751) (lf 95666572001326) (lf 8117504244514963456060) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 7896044228741662457902) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14430134423) (lf 1022425976460066828) (lf 14430134423) (lf 14430134423)) (node (lf 2040053) (lf 8117423154432903200782) (lf 2040053) (lf 2040053))) (node (node (lf 1812127759) (lf 1080966174210916410) (lf 1812127759) (lf 1812127759)) (node (lf 55531042054213) (lf 113255335444534) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 1022435873407041568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 6493947550754970746902) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3424597) (lf 7305766421785276301338) (lf 565253)) (node (lf 24741897609229) (lf 1144037459715145824) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 963882476215369804) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 6936651388628737638412) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 3506557) (lf 8560081975002093977638) (lf 113811198713999)) (node (lf 12685041829) (lf 1117004865827602476) (lf 12685041829) (lf 12685041829)) (node (lf 132506252353741) (lf 1144039658134208596) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 7010438366023221690382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972959257) (lf 102263641554998) (lf 8117459212916736180292) (lf 5972959257)) (node (lf 499771) (lf 8855364992568851546158) (lf 499771) (lf 499771)) (node (lf 103972048106303450790821912) (lf 1022401787740766228) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975))) (node (node (lf 123156108083344) (lf 1035940071326973957) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687883331) (lf 1080981565829988406) (lf 56630687883331) (lf 56630687883331)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491)) (node (lf 3522847) (lf 7674566193072293806102) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3408225) (lf 7674584212968361459744) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1117019160485757030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 8117288045344570212364) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 95666571690028) (lf 8560118009296671146032) (lf 5436088337)) (node (lf 31339772796967) (lf 1026938369496236076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 9371981935014948159574) (lf 1728707) (lf 1728707)) (node (lf 1085498367919390896) (lf 8117261024846317568014) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12550627475) (lf 126450682740741) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 8855446057362144362542) (lf 17114325167) (lf 17114325167)) (node (lf 1810587) (lf 1022413882503069718) (lf 1810587) (lf 1810587)) (node (lf 1121531563521802424) (lf 6936696429023057936404) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 56628003266595) (lf 1117005965339246597) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973286983) (lf 1144046255204073526) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 1022424880169648188) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178801) (lf 7969822184643240591382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3211625) (lf 8117414157129253093408) (lf 1384593)) (node (lf 7010555477762724118670) (lf 963865983540641836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730831) (lf 1117005965339295822) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 8117396131735627300876) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 126452763508780) (lf 8117423177522647384120) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 1144046255204073516) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 48934106587207) (lf 9150666050922397696102) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 7010555459613533536270) (lf 2007219) (lf 2007219))) (node (node (lf 4093911053) (lf 918836587625283642) (lf 4093911053) (lf 4093911053)) (node (lf 104466222547104) (lf 963872580610506806) (lf 104466222547104) (lf 104466222547104)) (node (lf 15034196172) (lf 1022421579353014298) (lf 15034196172) (lf 15034196172)) (node (lf 17114783983) (lf 101165002326036) (lf 17114783983) (lf 17114783983))) (node (node (lf 7046766631) (lf 126452763508820) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 9371873833230728282170) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 15235334214) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 8117504223624242528278) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 7969741122048971030554) (lf 1597575)) (node (lf 3959791659) (lf 1117010364258517078) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 8855464078357723643962) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 78074720927756) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5167751181) (lf 3375481) (lf 127554087092256) (lf 5167751181)) (node (lf 1080961229026295952) (lf 963872580610506796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192721) (lf 1026938369496236116) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 6124985643284297842702) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 1008901983103090734) (lf 120958896275516) (lf 963853893275631750)) (node (lf 103916399583387) (lf 9150422825756193669166) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076770979996205891734) (lf 1044959917515800588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 8560172033800502018062) (lf 8121147495) (lf 8121147495))) (node (node (lf 1288063580436119574) (lf 1144016568389681157) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 97926681115941660810297348) (lf 1080977167783411766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323032608) (lf 1022408385884373028) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293461) (lf 7231817313704694988822) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3408215) (lf 8560145018799807512602) (lf 1613957)) (node (lf 33538124849165) (lf 1080989263820882020) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 1080976068271833164) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 82472767504396) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7010609516003201613862) (lf 7600842263877932630150)) (node (lf 12685090965) (lf 1008919572671741996) (lf 12685090965) (lf 12685090965)) (node (lf 132506252353681) (lf 1117024657037197396) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 7969669057857863204878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 113254932594693) (lf 120959433146436) (lf 12416393367)) (node (lf 34638576148527) (lf 1008901980485746734) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043081) (lf 1022418280415428628) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 8117243013746342936596) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 1117004866834595916) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1035951066443415606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 6125057705276382412822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598057) (lf 3375461) (lf 8117315077937450762272) (lf 598057)) (node (lf 97318524510375) (lf 1117024657909678192) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 9371972922318135263308) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 6494001588452941152268) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 102263507337260) (lf 104465416306736) (lf 11879456911)) (node (lf 31339772698647) (lf 1026943867054456876) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 8486529217773582450784) (lf 46734814781461) (lf 46734814781461)) (node (lf 958563) (lf 6936696425724523053070) (lf 958563) (lf 958563))) (node (node (lf 2214813709) (lf 131948911968263) (lf 2214813709) (lf 2214813709)) (node (lf 12819341489) (lf 8855464071760653877294) (lf 12819341489) (lf 12819341489)) (node (lf 1810525) (lf 1022425977131155478) (lf 1810525) (lf 1810525)) (node (lf 208914994790492) (lf 8117288049742616723476) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88859811120685952419553286) (lf 1144027563506122759) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 7896125300132025040954) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022438074309378108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 7969840199041750106134) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646761) (lf 3391851) (lf 8117423164328507850784) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1116988373152940076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893197967) (lf 9150548944137946316878) (lf 13893197967) (lf 13893197967)) (node (lf 7315497005) (lf 103363488743436) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 139646432804869) (lf 114361557975096) (lf 12013723795)) (node (lf 2039993) (lf 927837185984872494) (lf 2039993) (lf 2039993)) (node (lf 103367511405016791359471638) (lf 1022395190134030348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 96766553096206) (lf 1859795) (lf 1859795))) (node (node (lf 6241296397) (lf 102263641767994) (lf 6241296397) (lf 6241296397)) (node (lf 4765294659) (lf 1080966172666970166) (lf 4765294659) (lf 4765294659)) (node (lf 15101255887) (lf 1022438072027676698) (lf 15101255887) (lf 15101255887)) (node (lf 3162371) (lf 7674701299961603538964) (lf 3162371) (lf 3162371))) (node (node (lf 3825606697) (lf 136347495596037) (lf 3825606697) (lf 3825606697)) (node (lf 5302214723) (lf 1035930175722389562) (lf 5302214723) (lf 5302214723)) (node (lf 66527500755045) (lf 15235416144) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 127553416003606) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 7010483408616565243930) (lf 155655)) (node (lf 12416524455) (lf 139646903238740) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 8412679170193105797178) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755017) (lf 1044959922884509788) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403029131) (lf 3408241) (lf 107762877497376) (lf 10403029131)) (node (lf 62125695688721) (lf 5637586988) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 9150593980134220103758) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 837765192095219717) (lf 7969849227131725791292) (lf 1220629)) (node (lf 1531963) (lf 1035923578652377134) (lf 1531963) (lf 1531963)) (node (lf 14564384967) (lf 1022405085738827788) (lf 14564384967) (lf 14564384967)) (node (lf 991349) (lf 7231970431693979353102) (lf 991349) (lf 991349))) (node (node (lf 10478164998020239884300) (lf 1008908580038639674) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 14161584323) (lf 963882476215304246) (lf 14161584323) (lf 14161584323)) (node (lf 2089167) (lf 1022413883174158368) (lf 2089167) (lf 2089167)) (node (lf 3383707) (lf 108861583835156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3539279) (lf 7010591495007622332442) (lf 1597587)) (node (lf 11745452195) (lf 1035951066443415557) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 9372026955618059157562) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803301) (lf 6789068428839538032652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112159850864772) (lf 3187075) (lf 103365099356196) (lf 112159850864772)) (node (lf 1532083) (lf 1116994970222805036) (lf 1532083) (lf 1532083)) (node (lf 114912858317001) (lf 1035951066443415636) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 8117234003248553295886) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 1080959577141149742) (lf 114361960628286) (lf 2214797335)) (node (lf 855787295844221082) (lf 8265060175009817395246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769431) (lf 1022401787338113038) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 114358739402766) (lf 8523800631) (lf 8523800631))) (node (node (lf 270361) (lf 927853682484691020) (lf 270361) (lf 270361)) (node (lf 1026930679425286276) (lf 125351037141046) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272225) (lf 15235055652) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 84672461881366) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3178841) (lf 114359544709146) (lf 1171591)) (node (lf 1433647) (lf 1144039658134208517) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 8486466156383682871372) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 84671790792716) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 9060139013) (lf 7969885243834116915238) (lf 2214731791)) (node (lf 12684927125) (lf 117653516222508) (lf 12684927125) (lf 12684927125)) (node (lf 8855446076609772716176) (lf 8855446079352376918102) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 6493947546356924235790) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458905) (lf 9060384822) (lf 127556637229126) (lf 12416458905)) (node (lf 8523341883) (lf 8265105211006091182126) (lf 8523341883) (lf 8523341883)) (node (lf 1008925627905540248) (lf 1022438071625023508) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 113643491687329514818043960) (lf 7010456383720266088468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10773096719422698307588) (lf 113258758045774) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 1080989262411497526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1022435874480783408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 8560036930209727168534) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3539301) (lf 96767761055776) (lf 1384583)) (node (lf 105015240155279) (lf 1144050653250650117) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920480632667160590) (lf 9372026965513663807564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1663147) (lf 7010555458514021908492) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 9060384812) (lf 108863462883376) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 1035953265466703916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 9371981940512506298464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 8117288046444081840142) (lf 974899) (lf 974899))) (node (node (lf 6241345557) (lf 139646432886789) (lf 6241345557) (lf 6241345557)) (node (lf 12685090993) (lf 9371981913024715604014) (lf 12685090993) (lf 12685090993)) (node (lf 6510321741) (lf 15234940950) (lf 6510321741) (lf 6510321741)) (node (lf 1711431637323710524) (lf 7010510426915794632724) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1035920284480454790) (lf 123154228576340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 9371864826031473524794) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 15235268670) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178809) (lf 8117423158830949711894) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7969714100451206758426) (lf 1138821)) (node (lf 15637749925) (lf 1026938369496236037) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 9371909862027747311674) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 5460875833932270125068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 3359091) (lf 7969930276531855818784) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 126450682740780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523155985) (lf 8855473096552094679118) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 114358605185036) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 927837185984806917) (lf 107764756545596) (lf 1237015)) (node (lf 11584834534455804051482) (lf 7527109347266800336942) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441649815) (lf 846753702403866636) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 103363622961166) (lf 958549) (lf 958549))) (node (node (lf 2214780943) (lf 1026922978682372154) (lf 2214780943) (lf 2214780943)) (node (lf 1613893) (lf 1080976068271767606) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 1022424878290599968) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 120956211920916) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3162451) (lf 8117414153830718210074) (lf 106501)) (node (lf 12550758539) (lf 1117015861816655968) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301387) (lf 8412643151291691417676) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899561) (lf 81373255860236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3154239499) (lf 3416479) (lf 120957285662756) (lf 3154239499)) (node (lf 12550824083) (lf 1008918473160097836) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595473) (lf 1035953265466703956) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 6493929531958414721038) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 127556100358206) (lf 3825410069)) (node (lf 1548349) (lf 927837186387722286) (lf 1548349) (lf 1548349)) (node (lf 66526426865737) (lf 1022431474152505358) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114800375) (lf 127552879132686) (lf 17114800375) (lf 17114800375))) (node (node (lf 6509830161) (lf 963882479503720524) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 1008923970718318646) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890896033) (lf 1022421580158320678) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440927) (lf 7010483406417541988374) (lf 3440927) (lf 3440927)))) (node (node (node (lf 204805) (lf 3293529) (lf 6493992592248802672672) (lf 204805)) (node (lf 34637904994319) (lf 1080990363332509798) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 8412724216084984234060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 7010483400919983849484) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 139647037456389) (lf 120957419880486) (lf 3288473613)) (node (lf 1098979476094877844) (lf 136347495596076) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1761491) (lf 8855464093750886432854) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587536) (lf 7305604285601620901902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 123154362794038) (lf 120960775323736) (lf 1269787)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 1117015867454455960) (lf 1022401787874983958) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136904835801273) (lf 84672327663636) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1026913085091496068) (lf 1026933973798649934) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 1117019159478976566) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 8117360108436166410262) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384581) (lf 3457383) (lf 8117396142730743578656) (lf 1384581)) (node (lf 105015105904783) (lf 837765192095219756) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448519) (lf 1026933971449708622) (lf 14027448519) (lf 14027448519)) (node (lf 925805) (lf 6936804511016068513804) (lf 925805) (lf 925805))) (node (node (lf 1543675923) (lf 125353251864620) (lf 127555160834096) (lf 1543675923)) (node (lf 66524279136281) (lf 1080990361923141676) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974726246480931749908) (lf 9371981942711529554020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023669) (lf 7305658328797149446158) (lf 2023669) (lf 2023669))) (node (node (lf 2214764557) (lf 918836583665713157) (lf 2214764557) (lf 2214764557)) (node (lf 855787295642878112) (lf 918836583665713206) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 761941) (lf 1022418280818081818) (lf 761941) (lf 761941)) (node (lf 210015244697662) (lf 7010591491709087449108) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 2751782949) (lf 125351037140999) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 8486430117691059191866) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1022435875957178438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 7969885235038023893014) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 6494001596149522546714) (lf 1138823)) (node (lf 8560118009301034123428) (lf 1080981565829988357) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 9150593969139103825978) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807751456828358694338600) (lf 6936615359831718608908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 8560262115688654241824) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 918836583665713196) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 9372026966613175435342) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 5534689832924518449166) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 963865983540641797) (lf 114361826410556) (lf 84023517546404981246148614)) (node (lf 105016045559979) (lf 8264979110216524578862) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577650887) (lf 1022431474018287628) (lf 16577650887) (lf 16577650887)) (node (lf 2007269) (lf 104463134605326) (lf 2007269) (lf 2007269))) (node (node (lf 4228079639) (lf 1116994970222804997) (lf 4228079639) (lf 4228079639)) (node (lf 55531042086981) (lf 963883575726948406) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098192) (lf 1022438072430329888) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244301) (lf 6789095455934860443670) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3473749) (lf 7674701303260138422298) (lf 1155205)) (node (lf 33538393350181) (lf 1035953265466703877) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849485) (lf 1008918473160163404) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063144) (lf 7010438364923710062604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198697611) (lf 3539325) (lf 96768163708966) (lf 113811198697611)) (node (lf 12685041813) (lf 1144026463994478636) (lf 12685041813) (lf 12685041813)) (node (lf 123709085556881) (lf 1080990361923141716) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 7231799294908138962958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 112155286749189) (lf 8117504248913009967172) (lf 5973155865)) (node (lf 499757) (lf 9150512897748741242926) (lf 499757) (lf 499757)) (node (lf 103972048137830297584074776) (lf 1022405086275698708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783959) (lf 6936651393026784149524) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422855203) (lf 1035940073541779532) (lf 3422855203) (lf 3422855203)) (node (lf 56630687948871) (lf 1117010363385823286) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1022438072832983078) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 7969714098252183502870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3440993) (lf 7969732118148251156512) (lf 335889)) (node (lf 91277957943850287122169870) (lf 1144040757645852677) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 8486529206778466173004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 87970325725196) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3624239109) (lf 101166881374256) (lf 5436219409)) (node (lf 31339772796951) (lf 1035945568885194796) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728659) (lf 9150666042126304673878) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 84671925010446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627467) (lf 126452763508790) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866543) (lf 9150593962542034059310) (lf 140200551866543) (lf 140200551866543)) (node (lf 1728667) (lf 1022418280549646358) (lf 1728667) (lf 1728667)) (node (lf 9187586568371679461560) (lf 7010483405318030360596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628540203047) (lf 1117005966212005966) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 1144050653250650166) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 1022425979681292348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 101165136543766) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646737) (lf 3260777) (lf 103364830920736) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1008901980485435436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448463) (lf 1144027563506171982) (lf 14027448463) (lf 14027448463)) (node (lf 7315693613) (lf 101164465455116) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 131950321729580) (lf 104465953177656) (lf 12013707411)) (node (lf 1405189058262794264) (lf 1144050653250650156) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 48934106488855) (lf 9372026979807314968678) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 7305703364793423233038) (lf 2023651) (lf 2023651))) (node (node (lf 6241394701) (lf 927843786745823290) (lf 6241394701) (lf 6241394701)) (node (lf 104465954111648) (lf 1008908577555300406) (lf 104465954111648) (lf 104465954111648)) (node (lf 1843415) (lf 1022425977399590938) (lf 1843415) (lf 1843415)) (node (lf 17114783935) (lf 7010609506107596963860) (lf 17114783935) (lf 17114783935))) (node (node (lf 3288670245) (lf 126452897726548) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 963872580610719802) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 1022435876628267088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 114359276273686) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 91269800181786) (lf 1204363)) (node (lf 3154468899) (lf 1144031961552699397) (lf 3154468899) (lf 3154468899)) (node (lf 51132727140365) (lf 9150611983537613340730) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803303) (lf 5682263784414951669772) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1008908577555300396) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1080981565829988436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 6493920524759159963662) (lf 17114734831) (lf 17114734831))) (node (node (lf 117657945956486) (lf 1026916381478387758) (lf 127555966140476) (lf 117657945956486)) (node (lf 105015911276715) (lf 9371783754641110941742) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 9396051980) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 107761669537806) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288063580436119566) (lf 1144016568860000314) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 125907840311491) (lf 1117005965339246646) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 1022420480512458788) (lf 15101305049) (lf 15101305049)) (node (lf 3326229) (lf 7305604289999667413014) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3424599) (lf 104463939911706) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1080989262411497479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 1117004865827668044) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 5903651734897633214476) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837190414786694) (lf 3441023) (lf 8117414160427787976742) (lf 927837190414786694)) (node (lf 16443220153) (lf 1026933971449659436) (lf 16443220153) (lf 16443220153)) (node (lf 8855446076609906966728) (lf 1144046255204073556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 8117243010447808053262) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877015) (lf 113258623778870) (lf 114362497499206) (lf 14563877015)) (node (lf 4228341815) (lf 1026916379263664174) (lf 4228341815) (lf 4228341815)) (node (lf 136903762043033) (lf 1022420479438716948) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 82473304375316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476983971) (lf 1144026463994478597) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1080987063388209206) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1022420481317765168) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 6494001593950499291158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 91270202834976) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 1117024658043895920) (lf 105015240155307) (lf 105015240155307)) (node (lf 43435743043599) (lf 8855473095452583051340) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958091) (lf 6936723446222775697420) (lf 1958091) (lf 1958091))) (node (node (lf 14026940559) (lf 102258474057735) (lf 7305793455477668479024) (lf 14026940559)) (node (lf 34638307680295) (lf 1035951066443415596) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133264076869) (lf 8855464099248444571744) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 7010483402019495477262) (lf 958547) (lf 958547))) (node (node (lf 4093911067) (lf 131950455947318) (lf 4093911067) (lf 4093911067)) (node (lf 12819341473) (lf 9150611976940543574062) (lf 12819341473) (lf 12819341473)) (node (lf 53332555767885) (lf 1022431474689376278) (lf 53332555767885) (lf 53332555767885)) (node (lf 208914994790460) (lf 87970862596116) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 96218610196643) (lf 1144027564110495822) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 8265060181606887161914) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 1044959920737026108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 8117414151631694954518) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 104464342564896) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 1144009971319816236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714439) (lf 9371909873022863589454) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 7674701295563557027852) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 139646903238700) (lf 118759604551736) (lf 14161207443)) (node (lf 16711622825) (lf 95663149203502) (lf 16711622825) (lf 16711622825)) (node (lf 12618104419557713690646) (lf 666609717308719116) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1859763) (lf 6936804512115580141582) (lf 1859763) (lf 1859763))) (node (node (lf 6241624085) (lf 963872580610506757) (lf 6241624085) (lf 6241624085)) (node (lf 5033730115) (lf 1116994970222805046) (lf 5033730115) (lf 5033730115)) (node (lf 17114603735) (lf 1044959918455324698) (lf 17114603735) (lf 17114603735)) (node (lf 3293443) (lf 7969849205141493235732) (lf 3293443) (lf 3293443))) (node (node (lf 7046832169) (lf 136348368306260) (lf 7046832169) (lf 7046832169)) (node (lf 5302214667) (lf 1080966172667183162) (lf 5302214667) (lf 5302214667)) (node (lf 57731273498665) (lf 1022438076188426328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ae8f5926c9047223441152d7a5aa39340b19004a5ab056c0b78e408f0f1e1c3f845058a0a1c0a95bc03900764ada969c5b103694b46110833d06194b3e4629224a59b1784951830ca597198436a51ff8d2a1cac0eb91ff04b11f2645d87c8a59307bc6dc52c78d4212b436752c58d3e1dea961c69d0be14b062c18546a57f1ccc29d8750a57b1a8c14b86d0a57316e495c52bb90da228c41052b98e26189c2e852b785fa0b3a431c88d10c54ad634885dea567226c3c6805e8947128c948d29100bd4a5e02f9297038d4ac643088a311614abe2a1807ea55b0b84448c8af11221bb23cdc8a90f354aae3f587d8a553150c953c4bd00fd1f8645187e09127228c44986ec9097226c4254799914e1e62952c7230d2212141d687732426177a951d2710fed47de39484f923ee177a3cac8a90f294a8606591dea53f0b748ef529d8292039c03f529b834a0de294cc14b0ea54a5e3db878a8fbf45c43ef52958a720b4e02f82d310994a46948878ca527212c948c89b10514a3e1b386d094972924525807ea51b037c03f528b829601fa944c29706ed4a1e14d829900fd4a16351827aa50704a409b84faa503133c1c583c4a4cb15a4932521d8d5a487293fc7350d4a1dea92ec72d24b949f610e8225038d491e923877aa4f7228c41f52798e4a4662412c85b104949de0a5821124eb03ac03f52738ffe1fea938c88d10dd47ce1a091f2a4df0a8419f830ca4db22e43f8876d0dce0c32935d18f115549a69088668a4cf22bc42a52658356167240ec8ab117620728fcc5b723f1498e39186910ed5498606e80baa4bf198c37e855aa4bb0454174525b876e177a92cc5670cfa02748c6525782c205cc7a352558d321dc2929c09d066e39ea928c4a90909485e24385f90d9d45668ab832b22b20ab490b524f85a6017a8abc667045a08bc8ab47eb91361faa926c87d115e207a925c84f0fdf21443f752498d021b3a923c6fb06494916345876aa4871a8c36a524190fe194a916c40b24591e063c088ac8f0f1e1c455875ea47f08a41a88328a47b08a4334522ba45620fa91dc22f02ae0caa91cc077246f01ec0da52358d2e1dc242cc7270edd1e0e3c18858a3bb017c8ee82f6a46703ec09052318d16467a902c52109f5152633d92048a8b151403d8548a45f1a64393834b0ed948b63508668a457228c45f4409881a102401552298eba489e3e992258e461a443b652238b6e178a910c5bb0d4e0f0c39c85f6a43f19e43b3c70f0ecd48761ab877aa437082410185d28bab198c03e82090406175290cc5bb0b7e079243dc78710f6194a90bc2af0822103c0155215880e100c0155213a3fa22fa908c5bd0b7e00aa907c7250ed5206e446881aa41b1aec905c8ad115e221a904d15d1109481e345876c8bab196420084090ba948163b1920391561e1c45c876aa4033e0c0b78e848fa747ac45c47858f0a1f4a8ffc5e10f9a47f6451886ca3f7086c1418254a2c7458c32951f9876e178a8fbc86f111a21028fad1e504a947ce150830c8bab0e8c2ea51f184420a8418a51ef827e04628f6c4cb09f147ae45d88aaa3d31dcc8f28258a3cf22343e751e58f9e2234460411b818202fc00f80730235478e0f186a903cd478602581e30d5246d28efc2f500be47763f682d391061e3a164c2c90dea0b4a8edc04b040a098c0f140f781f203dc38151d9854e0c92050c6a3014e0284340808b045619a28ebc5a90da9475628185090e0542261ea83df2111474e01c814300fd145e2f583eb0a2d47460dc81cea39f01341c484010789473634186810c7111ee23d8389078945568aa91cd07960f242378383089947361f283e70899455623d9154a397100433445178096145a8e4c1fd05e1471e0ac83230ab219a28e2c4050cd1470e03b807500c6145e0f380290791144e28b85130e0547061f3846f098946fe02683eb00fd46f684e86b7212546ee2dd87350e0546e618c8158a36f00dc05047b791521eda8d8c04b236146d6101804b0372079a8d9c263235d46c60f3801300fd46be025820503d1202e453880aa35b1cbc8d251ab896201fa8d4c3150346469e3f988af0f59469635683550ef5468e1a180b1033d4686181830500fd467e393834d0ee546761fa807ea337466c3b288ab0f0e1fc4447830d0c9e1bb28cdc6430c8e1bb4186889311461fd28ccc3470986460a8cbc651085546560398546a327132c29084f8a323103c1e3518f91761fc2261d1730ed912fe25f80770985463624583fb085145b633e916ca3170a9c16851898a42165a8c3c5b90ba14616202855aa3070d1c0a8918186620874188517f85fa0b328bec3ef0ea1323e6478cf6a2f745744295177822a06728b4c347066a45da1cfc39f0055323e8b4917b11561e1c45c8c8ea2f72bbc8bcc56922b545be8b78787115645e43f98781117a1dbc3b886db0c821d7a8bcc30f0dc245aa8bbc1510ad245bc3c388ab0ec21b6c370876f22eb0c3c8b9c8bd22e322bc3f9516f8fe222e418786e70edd45b604e8244991f1dbc3b887250d2e334c2c18c8ea2d70c44323875ea2d30d345e651678356166a8b2c69904361db432988bd22c722bc43e51618e0e19e43af515f85420c4a8aec8bb1171456e33d83370ec545662ad87010655455e2ad84d509ae00aa8aac389079918de1fd83b708c118d631a807d0c6d) (ReplayFast.packedGroup 6 0x132c5d448ad8eb215ec2a3478d979a07442fc895b17a60bbc2fe8217039a2f1a301cec11ace4cd2177c63d0c0607a408f807f05de1e3467a8bd316d23efc66b478d8c7a489a177c11f03d20bbc67a8bd316d24c8466b42ef8fe6047c0f482ef1612181c85d873f0a964332303cbcd0c0e2ed40ff80c30bba09342e8873f0f1a22b409981111f7522b64ae89590f1f017c3c788830fda0bc23c6c0db1e56169c2a645d19e064c7487d42ef8fe6047c0f4863d115a0bbc5b186050bfa17746b38b5d1fe60f241c187170ba10bbe02181ff0186075c1268a4d19a604547eb8ff71d820bbc39f83e101b2017c7fc8e3d0f1a1534577889b0b1a027441484a4915b3f2485d873f219a153485d82db218a06cc1bc83390af60d623f9c11f03d218f43f98cf517a62da466b81151f8d1fce08f81e90c7a1c1c4b08bcd176a2c2438e8ffd21a209341258f2f263e44bc06d851f213a1d040c4889f209a22bc1bc8319115a1fcc197916b16f925961e984a292c307a431e93288c0b04545a5460383d2382c98d807302462d945858bcf12c225947e890ef0c0618140f490b721d2177487383c90046009c05c81211dfa032c9914fd1a64e0a1c142824d1fa21adc30191df21f93f468a691051e5e477c05c83d300460f248a34b6580e63f44919813b0242009c00f83c901722d94833902503163bf25b2d327237a435435b913f1e4e17741268b64a637382c0f4811f00fe030c7e88b0b179e25844b2931b21de180c3029323a1ae4c8c7e9531b823e3f444b28961179e030c9938285049a4c6c35b860321fa3fdc991c12923bd4c6e08f8bb70a964c7a7e8d31b26563f4298dd3272656441416e8ffc9c1707a4705807326464c6c0a4813f20ce3f4c0c781891dfa4c94812532380e64cb49939337265e48cc09d932302414cde30086b7160e37f41268f27266b02e4999c08f26630244334532f80e619bc7fe932f0a3e05240a2909d1f224cc4583824d03123cbc992904ca6631c1c38e8741113e22bc45681710ebd4cbe9978283049a4c7c544532fa2a23ff4580931f0a4e063c58181b12379382e0f4807f1c16489e2a5931a9c174cb49938e0b0c022c1c1418a8e9c17047c383866f1c162c1c5d9824d0e3e4c7c28f854d03661d041bc889f065e22bc456875e9c17047c383866f0e3a382c1268f2f01b6036484e8e95244e147c3a0889f115e22b40ba875ea44f42747fe914d263e45442ca8189175e489c8264e0b8e3a453435a811f1c161c1c580932f0a3e15343a088a5113a223445d886f1172496c57e92450b022c32997cb011ffa4c7c8a8818f0a4e46f40d98b02a65b4ca4995811f027e4c6c35b90fd0e7e4522995d32b216e435c16e8fd2a6574c9c35b90fd05ba3fda994d0d1220a0b747fe9233023e04ec090807326474c8c84e5327a1a21adc8655325811a02e2991c01f01724356797818b20993f4685a90d505ba3f42990c1d7022a3f2298fcffd22a23cbc27b9147263b12041e54fbf822a075c7df4fc783ae3f1a98dd0ef21d61cfc86b53178e06041498b44d38cca08bc116870309a31344269802aa63341dc88b859522354c5e3328663012e484298ac6910bc1464606f846d262111a62349190a6271bc437b8750a623024405d530f808e012c13c530d8d3202c48cf91e504b54c2e38986270ea11dce34a87230ee54c261fd848b08c54c1e78b824d218945f6389917d0ba14c16812815d1cd91d6e7ba815b20551d663ac86ef0eb54c0e7418f8102de41f2957c541255d4c060ad816f1c894bde29f851ca59f393c7ab817d20f9489e2aa85b29f633b847d88195201127d68088fb9032a3b9a47ac6a109521b5243ec6a1095e1b523c3c03b00721e1c3fdc32f05fa0b223c3c07100de01ac036887d052e1a8c36a92bd0c3e27d48d6803d25721c5417e92b7053e1bec3aa88f50f0e26344a98a39149208741a091f30ff61ffc96747878cf646b43869227043a4bdc3c3834706191e1e3868786a5ef25a497787650fe322ac45d87f124dd4bbe2b78a06a44f19ec038806f00d601b44fa91ad052e267c91392d306ed489e19d85a525ed23d601e92b911ea237447788ff11b21c3491352eb8aba156a913c341244e00f495c92eb11dd27d614b86a304520d448d8827690fb00f495c803900c2004c01d806f25de1c5417e92b705920a7c37d81e3065e1d4c80c85f913ea0cec97492fd10fa4bfc4818341125d4bfe1a2833d12d14bf646c88d3067a23724fad2cd0cf621f410e830d0fe21fdc45d888d115621bc4fa891f0e1a1d942b7891293eb27d44a98a3925f316dc97c49f58b6a1c343b292fb25f215bc4fa52f98d2a1cac97c52fb8ade251243ec67b006e00f44c68909126626442da870d0436075c34a872b0bc221a443588bb115e2174455887d25f61712966c8f511b2234c46e85b70d2a1cac0eb822125994bd61a292f4a5f71d94329855d07f2105c22a8970a4cf499c45652f983ae178297bc991130e15a491452f58d3249b2979c12f23bd4bc64b8856b12f54bbe38a82a7256d4bb638692eb8ce61d7a80cc5bb20314ba639792c48f8b22343e252e7806e00f425a8456a5cb058c6b4505ba0023d440b18e48a033187c39892c29ecb40647b2815b20b54b8e1408254a5c33d7c96fce5725bb058c80952db8d4212b436a52d98c3e1a74368526d8ebe)) (q (ReplayFast.packedGroup 6 0x1341e541e9809607a20e7c03b039d029601b80a4838716fc0e1438d8b7a0e32086c039021902f602380bc8183011c06045e38b7617da08ec049023904860248120823f012408f40bf808e02fa05cc047017102ee02380ba814700dc05140a7806e029a08cc0490231174e2dc85d28baf16e42eb45d98b7617d22e8c5bb0be514ae2dd85f0875716ec2f743a5807a0e921d1c03d07450ea601e83a8874f00f41d34317807a0eaa17ac5b90bb10bbe0239190842f19fc95c40ab80964862006c11f179a2ed45848217001a02ac2fc88ad17a6161c1e58b9d25420edc03a90e703d2181c86440ab801a0bbc0558587254102ae03a80ab0c7a43ba177cb09176a2f34705858707962e7495080b1076e01d48738f230c7203642e68e89152208e4855424986a62df20e6d24d0ca502ae03a87f2801b19ac5e68bb50e5216dc584895b023e2f541a7886d117222ec455800d0bf209240e880ab17a61c1c2fe875d178e1a0c0e68b8f152201fc8b28607082a43a2055cbcd0bba07d42fc8bb516122f5443688bf114620fc394895d12b21cf43ac851f16c613fc86b90e921ce04441f083cb090202aa124c8c1111a21bc3e786590caa1ca434a85b70bc60eb41db8b9d090a02a4882400d979a2c245ea886d1182223443788b91176227439486950b6e25744ac925b0bbe4c540e9800d17a61c1c3a0852b09ee149c2e8400d8cb22f342db8b0917aa0d3c32a87290d2a21b4460888d10de496c5ce92a501524c540ea81d30bbe0ed43e7895d12b21cf412490d71fa6095c0888113044600343bf87ef05e909264ac895d179a1ca4584869517aa21b4460888d10de16dc2ef83b1069e4c540e9873d1f7e196432a925b173a4a9443f88b9117622ac42e866b0492194c177807512ca03648e68639171e17342b28a910ec608ec11b8e5a85df256c03f80b90c5e02145e3870d0b8a1d741c7855d082e113c5c7421785de047c5e68bb5042e0c5c35890d10bf21d642a385a71e014416301825aa1a32c245ea834f244a2304446886f0e7a1ca434a85b712ba25642ef93150762074c86890d71fa6044424180ab9dfa02ac8ef50d192b2257439e8b0917aa0d3c2db9225118222344378729262a074c34a85df07623efc4ad824d04920fe45e3862f00fe030c7e8c4831e064c6c7604f0186f20ddc669c33906b117562db87130eaa147c4b091f6842f2f345da872916121a542db895d12b2047c5e98707062e2f54358834f244a116445c88c11176223444e886f042e177c3a08743262a04dc27b852703a617467fb8fc71fa5085e5e68b0917aa0d3c91288bf114620fc5e9895b042e17440f4807f2176431439f8fd10a9a43322e8cbd319a62ed210bcbd3179a17e45da87290bba489c12685d10e7e2bba0e6c1cd042d0c5e5848bb5179a1aac1e58b9d25420edc03a90e703d21de4864824b22450bbe5e68bb50e522c2434a85b712ba256408f85d505de1cf47808bd5069e4894460888d10de4c542ef81d307620c5c86b90e91fa6372c08891df0186032c99a8efc862f047c4ac895d176a1cf45848bd5069e16dc394922511822234437931503a61a542ef83b11f7e496c5ce895b04920fe45e385b90c5e01fc06183171fd24c6c87b43178b6e0d6420592a50cd2036c18b837892cb030c5848bd5069e25744ac8bbf1fa23fa4893811112c93f461ac81b306720de21fcd2251182223443f88b9117621742db86730e1a17149148653071e157420b83f9089a2e3a7dfd14d220a43bc98e8ffc9e03161c5848bb5179a0f2c5ce80b1076e3c8c6fa93330181382e5da8bcd1f7e0f2c5ce83b7228d21b61a787728f1b19e45c7460384362a4223dc32f25350bbe2ea8bcd176a1ca458486950b6e256c08f8bd305de1c1c03a81ed25421e3431a82090b7211ec30185e11f9221a443693351176228c779889d117e066c3a092250a4e2f542c08bbe88f74a8422c8bcd0b6e2c245da895d12b2047c8748fd3266a044477e819b0156382c2c6858112ca2f54873847b2549382e5e98bb50a9a2efc29390ea8c072f4c5e68bb50e522c2434a85b7023e092c12686031c162f543b988b9118222ec446889d10de1d0427b85de9c174a845e98bb50b024cd42a68bbf0a4e3caa3c6c7290d2a16dc70690ef1ffa4cd4797824d21a217840f58869005222ec1e4889d228e13dc3a045d592b61e347058f01216e372c0f491b503d606fc03a90a3005219a47e885d508022f1c1d285c321c53c0639e8bb512ba256408f81ff1e0201d406181e9219642ec7e483e126353c060ff873d0bf22f345da872916121a542db895d12b2047c78092a11f7e2f541a787731182223443785e3075a0f5c98f81eb004202e4990c40b09094c7e8658fc9263b035c98dc11123bd4a865848bb5179a0f2c5ce80bf016245ae1db8f229e0342ec6e98f0103d606fc86ac40b0cd13f465848bb5179a0f2c5ce80bf01623bde1db8ef68efb1df40064fc781ae25927dfc7590b02151a780cb09176a2f341e58b9d017e02c41db8f009c171e345da895b17a60bbc669c54b179a17f45e385b919a61cfc86687172435334e87f8b658a462ea23c6cbcd12ba256408f81f50bba1e3439e8b6321ae43a47e990e702520f841e5848125423bf25b1c5f90eb2147c5e685dd176a1ca4584824b115a2f543b988bf114620fc577c4f912c3) (q (ReplayFast.packedGroup 6 0x2f545e6926311861e0c8fd51ff8ad21d728fdcbb5177e2ea4456c521115947de2c1800ca3d31714273883910c900365df8bcd001a2f5493188bd0f0247a28f8c56523df19e43ae51e997521c3c2b0847b0eb900365ce8bbf001a2f348b58bb507960edc8f48bd30a9a149c8a151e9a35a00328b5c737234918de2458636a2cb08848b5400da2ca15e4006516b866a1d941fcd26b062100368b2800d090e2c245e68b9d01620fe45ea91e30afe2ed41e5916aa3c7037c05f51e181d206d28e8c5070a9947263c18596a2cb00348b28bbf090e2c245e6858717aa0d3c3b988c323231e0c93251898ac246228b2cbbf161213145ce80e901be02c40d58ee887f30d3c3b988c110461a540588465076e15dc5da400d801a16141fc51059dd2064476050ab83fa477a7e8c2130c712bbe07d811887f300345e683f916122f541a7877311861e0c5e98ba90aee2efc45dc52d115b15848b346038cf648a22eac7910fde4722294c70b0a5a1d0220bc7910fba0a4220ac52d17510fe60068b0917aa0d3c5e687331752105c1fc870f082a2ea4387873316122f541a78bcd042618e438987550a762efc2b0922908f719ec5484417975219ac38792290ac215dc5df43f997521ccc5848bd5069e2f3438783f9082b1d643a9853b0e262efc5e385610ce648a21fccbcd16122f541a7877317521ccc4618783117a1e0438783f90e261d5428f853b177e15843b0847b0b350fe62fc8b0917aa0d3c5e68695178e180c1fc43b18e2618e2089c3970b8902be3398764801b003405781d317a61c1c8d7811f179a2c2434a895f02260ec420a858707962e7495080b101ba3c8a20acbd3176a0eb42ee83b721762e7439f85810a9a45f21d8cbd3176a2f347fe83b1076e13dc5ce91510b0215321d8cbcd176a1ca48a385df079649c42c088a5177e0756293874082271c1c8d78bcd176a1ca408f8b090d2a16dc5ea834f0ee6230445f811323ce49c443081d50bfa17745e383b122aa0ed4341866b15222e3c9149165082a105c89c43b58e2e461a1d8cb0917aa0d3c8918ff323220d94791818f2119075639485df0e8213dc7fe41d3842618f2057c00d176a2f34584895f12b602bc32a81d30e5e22b43bd821300fe0374548835306ba161c5be83cb173a0ccc1db80b11e11074e057800d235e2f345da8729023e2c245ea834f0ee6230445f91e724e249ec0e985f90eb2147c08985dd15dd074e5848bd5069e196432a87290d2a16dc2ef88a3075a2e748c88484815f003458480af220a2f3434a81d30bf222b20e9cbcd176a0edc39788ad0426175431c411181ba02fa057c73d001a46bc5e68bb50e52047c584869517aa0d3c3b988c1117e479c93d80af0bf21d6428f81130bba074c27f811103aa0f2c2fc91d10eb107565848bd5069e25644ae913f21f6448c1f08365232242348ef80c71e45044e1a78281218a22ec7e48365031e417a057cb0917aa0d3c5e68773118249c40068bb50e521a542db895f12b617842ef88a303aa074c1d883b5173a02bc294807f0426383472d81128a532f542db80dd0227102c95240af976a047c584895912ba120c2948ffd229a3cbc0888113019602bc85545298e7a2ed408f8b0912be25644ae895b042601fc06191d10af22efc7e880af21a23f5c7fc852923bd47462bc8546a373086c4455191850202a43018256801b257c006517da19a17748a1515587060f22882c587173943be2fe8740a1a3044408990ab8efa1e227e3c5230e813efe97e92cc9e0301147e34e5b808e4cd2705c5b723ed2d8e25d92a891771a648f440a1806e0282457c349261922a62dc917c914f16dc8ff48a38e52496a450c04d22a918de3498636913716dc98a489982e64c0244bc17125a922562db92b4911f1ccc97b488d806649f2441c68f23f5046e024811a90ef0cf48f84869810e46e22e2c5b50b89177e2db85de839300cc0e441c78066071a1cdc03507350e6601a8398873b00d41ce409f805e027a08bc041022d04260188108816700fc05941d9808607620edc04303b5077602181dc877701141dd43b9808a0ee21dec045077917862db85e08f8722bc3e14819915e2062419c8af1065217e457885e8f2722ec3c9485b917621a241dc8bb10751eae45d87aa900b220c402482b910621da3edc8830fb52046441882a901f220c40847bd91361ef23ffc89b101d1f963ff87e48f8f1ffc3e347b58ffe1ed2421c85b108520e642d88388f67216c3d947a990b61ea2445c88d248121e6446888a90c3228c4504835914620d2404c8a310c11ff63fe8808905b1ff441648158ffa2052428c85110f11f7642887dc8f7f21443df47b990a21ee2401c8a91005133645384cc8efb229c3be47bb914e1eea376c8990dd9220644b86ec905f22543764793911e1bb2329c8810ca5133641784cc80bf1e4c02f47918f22017a3c5c78b00bd1e263c4805e8b8f16d42e345c98b6a1722234c04d08d12596023931091eb01248f748b98e2a4ada43fc04724c121be2dd92c2907f1a0447a47f38d024b9a3e7c04d25011dfe10191e08d63012c8f1460781c646da2fbc5b9243517d602492328be71a5c90745f18406474228bc2090a2d17be04391b683c7012c0f141e5809607920f3c04b03cd07ae02581ea879301341e443cd809a0f321e3c04d078d0f1602683c48797) (ReplayFast.packedGroup 6 0x345ce824917aa0a542ed8491177e15dc38285db09222efc5da85f3117a1e043c688c30f6622fc430927b1182479c39286f30dde1a5c4ac895d1752132c38a8bd30a461d043a284f909f617e410083ad07660ebc1d585d90cbe1aa40e8855b1612053c1a780b104b6067c12c821f0446034c868449197521c1434b895912ba158438a8bd30e361dac45f88bd118621843c087830eba19cc2484295852a2f4c0068b9d04922f5434b871b0ed6230441188bf106a49ec43088bd0bee18545c78ba8a10b02c478b4b8f8f021c1c5e3867310eb15bc3ae461597a615dc5da8b9d1752170438385db12b2257429184cb0e821d1427c83d7250608041d9861510ea21444018791015a42145c783fb091e118a842c5c108260e6c2b784e68bef2e741248bd5052a2f4c0068bbf0d2e1c6c3b588c30f0622f43c088bf10c2176c38385f7178e19cc8ff45f792b225742e08ba909231c1c29685610e82166c2cb8745035a06bc24882010f22214430a4295852a00343988b9d04922f542dd8bbf0b16133c38185f7001a1cc42dd84cf0e0642145d4521b8fa61d7a842cbc70e1a19cc34b85610eba22ac8ae8771068e0a9c5be45f78e6218743a885070756176432a86a90bee49327f5c7650c4b20e445a4295801a1cc4312824917aa15dc5da8725173a1a5c2dd895f12b62ea498e876d06760d1c1a78b7d161208a43549327178e486c5c78317072e15ac9948feb0eaa468482082950b66037c13d4feb8a86169c08f908503223faa994c5530d0a19a290dc7310c4a15dc4af895b080a15cc90d87552342410425b85b2a4370d3c58486a9068e2df4114833b0e62257c4ad85430b4a486490d827b0e9e468406c83ab2646113a993c7310c3a4c9617e8752a63b15dc5da8ba909961c3c006873104922f5439285bb117e22f493d878125ee2f1c2da867311260a7c38185510aae1c3c4af895b0ade1d94197833522b22df297bc7310c3a1d443a9851f060613e41d683ab0bb2195435881b90ba5092697b871517a615ec5df8585176a149c006927f175215142b0914f0aaa41240a88248a5ef003497b931ca6470e0c1e2531f8aca47c424591c9a39222d298ecbd30e0e15ec5df8585176a149c38f8ba90a8a1584265914f1c0615542a8904923760a7c449888110ae210c2cd818909f54bde2bd858525ed4c6e3af926b061d4bde00692f7178e2ed45df870d0ce62ea429085610eba4c5645a88378f06459a2afc6750a421c44265855f072e139c211881b106d4c360a89164a5ef1cd430e92f7261a1d42988c84311014c36352873507d20fdc1d553018d4a1cd42f183ab041218fa312c5410c4a1d4297bc6a50e6a18743a983ab0a56081c1e28029235a078a973c1891fd14b5608c851ca59b0d5493f52c3a126423422e8ee8a56f08240f1524d8382078a5e6c3990ffa017a23dc52309f100360068579179a11ec5da800d173a0edc5d48bcd0af62f5493188bd0f021c3c3c6856f0eba4514335867911422e3a23dc577001b0034926858708f522ee72d848488f7003445d8b9d08f62ea295ac8a30e82216c44e447b979a2ed41db8bd3177e1c7423d92c291772ea40068bd30b0a2f545df88bb179900360068ba8a4c3426484684f71f7500360068bcd177e4adc5da858724c22f52006cbcd177e4adc5da8729001a2e742c583b70e5e4ad45d492c38a42158438784cb09f21d7495cc78110794ade0068bcd0e662ea438792b50ac21d74455915d0b0a498c5ea52b58cd619cc5e388a98c5a22a21d0c6830742461a954c22904fd4a9617582caa543023405c529b8f02227a5b2c0fb082b04f408c400d801a0bac5e6841525362f4c38e8577176a15ec5ea9263117e21843838b650e894a6e17e800ca08306cc8d04415801a2efc8208bd505fa2f3493188bf10c21c8c1758bd30e0e10543a2527d8e1217f43a150418b0a41042c3927ca08316145da800d179a161c5ce83cb076e2e74397895f12b6469418291a11612047c0588ff31e46036c8a3908d0312410292dc27b04fa089c0f3523384520c928a3c08d018143ee84e90990e7e41c23eec7910fba0a3a4b0c5fd022719d4089400d92c215e44b0800d00e601e45e68b9d24b62f4c31e8577176a0f2c1db90fb228e1cfc8a18149027e42347f9818f031248ca940c67b0ec9496e5e68961001a150c03c87590c721c4c3aa872f17aa1a4437d85f907622ed439485b7173a228c8fe88bf10da1db4584833b068e2df41148339064925864b0925b24fa161c926cbd5177e2f349268bd2a4fb2ed45df8bd30a4e2f345ce83cb076e15148a1525b92c22ed45df925b17aa2f345d49261a4c6230c3c188aca4b7161c4b0800d00e6257c2c591ad254125865e6800d00f201cc1d88bd30c7a25845df8bd5249b2ea445dd26311861e0c45d49618e6e16248d28b9d179a2c240f480bf01623bcc7818f2f0bba1cfc79185071e550ec639980790a7e1d641d887548f1b15742b9878d0eb900360068bcd0b6e15dc2bd8579176a2f545ce83cb0d22498c1db88c121f649c4451896117a61cfc2a5914292c325849075241811a21fa919cf232082489e04680baa437256c4af921906760d1c1bb8b7d0b4e06cc114875900fe082413b520f8e52230490788bea4330a54149807ea41f49c493d889509f217e48fbc51f0eb1003600691f70b0e)))) (q (q (ReplayFast.packedGroup 6 0x8b4195479d8fde1e72a1dc1410219472e1d383a30d06472aa1cc5cb08760e92a1bc65b0cce114aa1ac6c70d8219a2a09c3f10d02504aa19c67f0c7550c62d586d4a85f1c5c17a47a7902a1e9aa16c4e306fa0e62a15c0eb098d50a6039854ca2fb45f48a854278882131aa12c0e50989508e1f583caa843195432f8452958f50842968527158d5086567852115b5507e3fe879ea83b01f403a84c4a83703ec47a5419821a153ca0bc71501ed4836337920ca82b04549f08ff886df0be41b754138b960e92a08c5cf074d503e0808702a81b080c0f1540b81ea0432a04c0870145501e39b877aa80b020c05946e9810a036405d46e38dc61ba4a01c76d22e745cc186520da41a1d72a00c20d039d4ffe38785610ec1002e927805f0f46205408b800b07714ff6320876ca7f703240639062a7f303540658ed883bb07c40ee53f787be37ea6dacdef1b6a177470053f58f22214430c53f38cf61c3c3af48958e4648949098894a7e31c1c91453ed8ce645928aac3e522a94fae1d3844ca7cf461c1d09154a7bf1c3491453d1868608848d191a706214e2e3b8917b0b391ec639987b0a5ef075c4574edd869a0032708c67b0ec52cd616e825a8f630a9c38a832b0cca1c0a3d7c1490a8e01dc0da46058aaa4f449ef859f0b4615cc2bc85770c091b763e987628c0b15743d78339247e003459a88c1117a1e0430287b10aba2acc3b286dd0e1e2d046398c3d159a0fec8dc47b182ea057c19b82a7247603040528ac314f602c47084605801a2cd446187b3117a1e041a686050f6215741538ab324761d94060870f1dba2d040588c728f630cdc0b482a7247603040528ac314f602c470947af997e319c64b8cd906720fec33c84cb0e1e48fc0068b6b0e5a04541a4869b01621ebc0d081a302ba057c3b288b31162206c411927b0856119c9c08397076e33ec67892f719ed1ebe39684cb0f621ebc938927b27024e2c67d53dfa7a24f9c9ef855527d6331c19c8725247e2d549d988bd0f024fb29f7c761066e2b829f5c339035600349da88c30f062304938834d0aba166c28f8727247e4fc49f793eaa7e32d044ae8b4aa7df0bf49c68759272e323a9f3c33927cd4ee6455915d27714f9e2c193df0aaa48fc0068b35117a1e049f381ab27db15749f653e7a7be15540068583247e2cd445e87810aba4f9c9f6cca927aa2b829f3d3df0aaa00342c1923f166a230c3c18727069a15749f393eba6aa166c9cf867b159a14b457953e7a7be15542c1923f001a15749f353e9875a11929f3cb3511861e0c2cd93e38a3e4e229efd3d127be4f8a9f2c0e1014d4f8e66c8ceb0356157400681150e5a4f0c65f53e18276047a9efd3d10aaa160c19c8c97247e2dac05882a72476030457a83371e1d4f7606d80bea7b7036405353d98d321db276fc1951dbd4f462aa835306724f429e1c521278648129ebc7070ec14f5619b9280a7a7132c9c052818e1e4a029e8c32706521bec330877aa79f14842cd53cd8cea4ea29e5d24f109a14d29e4c5270a4232f29e3c6790ec54f1607d811ca787166c9e0c83b10a54efe5f8848b17c54ef638d939ea77701cc08653b9a76a00329dbc6a70e720f0c1d553b5869a21629d9c34f0edd49561a79254a7631c3c3b053af8e3a224a9d6c33525d94eae339867b15d14ea61cb85c8956719e45594605833e067408a8605016231ea269c2a709a647629d3c7810ec94e960eb925c88131024334465381620fec12d87850ca54e8e3ec87eb05ed4e8633c939f8eba4e763e9876ea73714ec9c453998e721c0a9cbc5f925f14e56419883ca727021401553918cf61d729c7c7310bc54bde38992f6a71b1cc49bc535f86a24d7a9c5c33926f20bf4398875906e633dc2fc835125f22daa9c4c73326f14e1e393872119f52cd68cf93850d322cd29c2c697233d4e0e3979378a703045429184faa6ff148c273537d8e5a1c8466b537b8cf60cdc11f53798e2a0bf43aa53778cc21e329bac115076e14029b9c2a706552ace33d8ab2a6e31dcc9b7d21325f14db61538326a6d70cfc61351b98d3646e29b4c22f06514d9e2fc852aa6cb111433453638ec20cdc56c536185024d6a9afc2290f194d7610e833324dd4d6e058869b04ad4d660c4818d1fc94d5e09085f501fa0c9a9aac7070e1e32f29a9c79311554d4603e80790a9d4d3e0eb90c4a69b02c434d9308a6234c4427d534b822a1cb4902c4cb24094d2638391f0a2ff1c548bf534785420c3a9a2c13f023d4d0e1a4833f16354d0634181cea67f081c0f4533d80ea01e40da533b8dde1bd43bd8661064942f60eb90bca4d3055c0aa832324d14ce603984c6a66f05441875335854e0b32999c4870b394cbe09d811888f7132c23d531d8d2e48d4245931d26114cb63cd878aa6571a0c1d353298d5e19a2993c4cb09cd4c760c9859ca5070a9c3815233a4ce166a250d291094148ae45e87810eb947fe339870d0eb947ee04780c0a1a302248db4b9d828e01fa0c1c7a903052e3e0c8876e9613149c8b3495d8e1e1c942908959852a166a3c6c33923b1185638185f7870e0e8a1d7c351246500360068579075d12468b9876e875f00342c18587075e2f521d9d22b09f50ebe5da872517522efc387856123f60a5642a88530f02457412cc75d0c821daa124c3ad09f1088e2fc83ad0755087e2a88702801b) (ReplayFast.packedGroup 6 0x55640cf4aef82762bbaaafc5bd0b7201ec1d3555d81b6489a07fc13b01fe4f142ad555ba76a45dcaacc7b31185555e14b9284aaab0504086940b01f2156aaa9c4cf0b155546011802709aa05642ad554f81c217ba91bc0e9246e1312aa6c7290a464ad2aa5c707292155262b8856f186d551e8db8456aa8b1a741d55543876e17f47055541a49e213429b540f8206503aa9fc03507b2493aa9ec019002205141f9807eaa770fa403f553989021ba2a6cc0e529b154de23b80df017554d63f782f6aa6705242a747a7822e1e9c1dd5531829253e2a97c01f236d54b628b8532aa5717ac0f3552987ce11bc1e2552787e20e9aa92c3eb0791548e22380a2aa43052c3a783f70a95547e07080a2aa3b03848db551b87060f941d1551987de151aa8bc6ad24fe52b413b5515842a01faa89c0bf06aa162aa88d1ad0b15543e3f787a4aa1b189c33f86d0aa170fa41e2550981ea53c2a83c00f002e01faa0bd41702190b0e07b810c85670b0c1598702aa0b01cc03b854eaa070fcc07484c0aa0322444359222979b01141be8bcca9ff02240458668a49714e492582f6a9fb173c1d2541187e25042a7dc079023d53e601b80e100fd11b623684790cd153de1e8837d07720e64401880ca58f1c1c3af426b8cfe4b1a130c26104d619a2218c0e50862022c05154f58472027aa79c5a303691efe021878e83b71efc0ed40ff8a2a03fc08e54f1828a04328cac0772329203e24092268007203c9278003077153be26284c129db1a0422a519d81d6467205ec26503ca008405e4e1f87da10e41d14897912e387c0af8e28a9cb53940ba815f1a0953ae27b8d64a9d30234908529f9af616546bc4daf9bca344c6e78daf1ab6080401780cd02664a7a964c0c71a5d369669b81311b2932be3008cae98c317ec63041f583ea4b246d254e7826a04b46a240d981b2021405c54e59ae6057468854e39b9a05d468654e1a49e1cfc3f682f6a9bf05142a754dd81ae032469754db827203cc08654d98882028a0fac1fb03ea36726d0c0350066368269fcd3f02e2057c69a4d3f9a7e056c6b954d7819a035468b54d5888e0ea2a69c01700c6028a6e4d4d31b9207c46dc54d383fe07d46d454bf87d252faa68cd450b2a350aa67c7a90ff132e665985fb1971533661f8c3b0bfa30e2671d4cd19ba182c67154cd8bfa180466f54cb803e028a6c7c5c31b1d532602280411ab9531e37b86fd0b7616f428e846f078d53167068e050e7e374a8f4c675072e47a2a61cdeb09c63812a60c5b90b7a0e9aa5fc5bb0b7a141c1e454bd9c0a37f42ca8d9aa97710e4a5cc3ed074952de16e8d50942300e450854b58b7216ec03480670c7152cea598d1b02de351aa59c17302ee340278fce0702c23c7aa58c1e704ed509e07294269e0311747804f1f9afe381c0b981771a923474508c0f5010e4842500c5b90b7601ec03c863893df0fd436680eb0989143e020850f1d810b4e1698532900b195432d827a8bdb0e0c1d3450f808a3c8c28c850e8a2f2014426450f8a1e01ec08f450f8bda3cac0228f2300863bcc28b8f2f0242143c01380f31d521c5438b83a71e3e138c50089ef0e7e170c78182c31dd917b60228f230a1e04fc1f487150a95143e0218ef3008a3c8c6998a11027e143c1f4811d004e511c2f683c8a95f511c08c4a119422011428c8f229423010c77980451e4628442f68d33148b511c0904a119e56010c77980451e46455478f94af236a145c77685d71e5e170c4f78a110a462912a57c517295e04f43ac54af823a145c0128759295b081c0f354ab81e604e408e54a9855a08b419254a78bc64adc1d5536982ae4da2a30c70928c151f6397947ca94b03a40758374a9471a0425c80e108a5528634084a9090a5114229549f81b64a82a4ec6cb0d8a19a2a4dc6d706da1d62a4cd1a100fe18cc3ac54978e4e1db2a4ac69d0c3e1b3aa49c69f28f9524690d876a8db34a1c36bc6d90caa1b5aa47c681096a1b3a451c5b71145523638085510aae455c196548b8eba4a6c3a052b58d1a16dc30092b4a91304f408f548790b622aaa42c8b310f21ae2a41c55722b152063058740a8ff1f4c91a547d86a61deaa3dd35728f304547ec54778eda1934186547590c22222a39c61b0d3a1b3aa38c53b0ea951be1f88316a8db1b8436d86df0e0a1f8493d82e709f60bac28f8754a8bb19bca2e92ed0e1a0cdc3ae856f14e545de1a69176a54b230445f886310c2171c3a181c525495176337868b28ba51b42b78b13066a1d7c36d919914e551b63b1875d066a1c3c58954658df60b2aa2ec3390cde51942ae856f0ae251743af8705054e2cfc48a8913164645640aa923b0d06519c0e5839f28d5519e1539466a8d7101491d8455089a03948db545d8ade5172a34c7b30339519e8c582cb02860432a32c66f0ec61d7419b870f14e5518e42f8886a8c3182c2e2545f8ad20cd43b1545d866e29caa2dd2090ed55166202844ca8af17748a95455899e1c0aa29c56128a31c3c3ae4c8f991e338aa27d2f903ae21cc3f282e8a897512c47a544d8c661e1c03f544b81fa03fca2452d381d24b4aa24c74d0e961c0a3cec0f72875016e02d805d05e61e74084544781fe03f43815445810a03648db54438d5209daa20c4e3287f03bc084538f8c724e3c31f445788ae19642274437889610dc334543d855a)) (q (ReplayFast.packedGroup 6 0x114c01e9214840f01e4103810d059d5536385954caa031cb42db83b72a02220417188430a010e7e0e5839e9ae349c49114d0f9a1e35c4adac0870149500615395b501ea462ca0082ccab6b0a9ca3381cf00f2083408682ccab67479c3f154658dde5192ad8c5f90d7556be11491d8ab5b451c060808f065556ae0c58f0eab53522408f81390599569e202868124d1569638d87271755568e14086d6ab4319cc38685c6ab3f0a9c91d8155099e4844941559d80560134abf559b80520e2cabf55998b7627dc90851ab896e46aaacbc7f10ebd5656397877aab2717f497c559187d60f12ac7c75f0fa64ed2aacc699016255643b6558d8d1e1a6465f558b8f8e22da90dd21b0ed94a9e25d92a6995f182c65746538d36194aa80c5b72a015136318944ca45719bc915557d8cde55f2000c3d500013a8e1ed8ea2979b0f445e652b58e524ad29c0c72d2701130e39384c2aa9701cca05451787aa145a3e7c70f0f9d520e38d954aa89f1caca2753e78aa2520a371c68327cd192632486e2a7a71cb49e943b180f60ec2ac0c2a12b0155fe352957ea92f1a2ca4b532787da4c9a995c441265553d606794f4ab1315a4aa45551881e554205ec0dd01794b4e0a092d2a85b0f54a1654418256510293ec71d24f9561e23b91e2a8730fd4a1c447187d611c2a7ec3f129f954ae104952aaa0716c4a8154618cda5182451c693114551ce33f9472a80b0314a0253d58ade4f52ac2c20b039d4fee06593faa7f3035c9fc4ab38cde2aca9d5c66f2755226e391889aab070504a05450f807e143a2f6c3e50bd94c8e1f794c08eff0f94991446987ce11a20dcc1b90efd17c601d85f089870d0426191f2ab0308741a0830caaff1cd4a53522ba456525a925c2ab249555f690d9496a3cb47949ad557b8c520e82abcc67b1591491e1a99246a80719043239402aaef110436a557584b61944233557387ee153aab8c5190bc555be20286f90ab54a2e108928aaadb0fd4366956b842618fa28bc12b06fa13dc1ce85170a69002e0a1800a9d4b163c752556987be035c3c447a381ca029a1e5c3e708de0f2a005c2c50585000e39c85d88003011427b800b000600043d18116876b0ed40e755678e26174aab2c0df08ee489aaa9c6af090954f609b92b2aa5b038c2f7543781ba4a82a14c0e508825022a06c01d074d4d1e0a2953d02194c9e01e80e5087a01fc00e83a4a33b084c8ce5301812a024c33444c781d2131a238c5e708e20f1a925c2a9005548de01481cea39706e4a064fdb81be1302784c6a108023bde34086688fbf055401542e985420ba43ef830c9d4b0f6426f841b1d4754b41cc48c58e6e4b12130c261100b037472d47cf8ad64c9a211c3fb084509f637986f90ea909ee1f383c684eb01dca1440ff84fa198413a405b8aba15a42b79549080a555413d8cad0f9e2cf41a7805b01fe31b422791470162559c0be954f1c3103fe2b4856f0f9e2cf402d827b195a0d3c2ae9549080a55540d28583193603fc5d2955b022a059c79c405b84f632b434c855d2a921014aaa81a506be0d941b18805107e32a4337858319361ebc07f8725118a43648798f7b2a96446c7f081fd026e03bc925811500b523160b68ef6900b32b434c834f0aba31b422780b1029e067c3da88c50ee11f3e2b7856904f632b4aa484050aba3a8c6368697089e053c3e7833b06a22e945fc919f066a22f48b893468f9f15a42b787cf2a9210144f389e90aba3c2409d85690ade09ec656855d2a9210143e78ea3089e162caaa8ba50e4e0d34402836b221605fc7c1480593d2279c784814900e62014ab28c6d0d2e48e491b94c70d4619a456482291d493c2691c933d036a53e490c80e9100a114a77bd17717493a8e20289e713d23bdc2ad8ea302a22fe41a8948c9def053c7514ea5a3322fe2751c1a51d491f3e13d8cad2a92101491c855d034a036c3e786af016e3a8c0a78ea58b06326caad8ba49d47101492f855b288a11dc26a9547286e472a3e7d227089f554c2ad427baa9210142ae8587089e156c3e78b3d2aba1ab41aa858718da10142c280ff193648e499e827b17f2554419a83c524fe329c5d2925b076e04541b58fda84f71ab41aa822904f60dac92347cf8aba161c63684050b0a03fc64d9555048e02c48a38ea30f9e3a5a751c55d080a161464d87af01fe161c6368247228e3a8c058814f13ce27a40d2817d02fe4f445fc815702aa484475294a30d021a7c334831d236e385a752c35318da02c464d89e713d248e465492371d4a385c75994a901c213dc015954707063c22752c35318da326c1b5927f1592329c1e582831ded3a8e0588ebd0f9f04545d2444f8aba55242c38c6d080a16143d78c9b2aaa27a426a8557089e01cc3e783b72ad2329c9808b3d017e02c475281671da51f3e2ae9549080a27a426a844f00e648e42c387cf0aae1be463695551d46469459e4ea3848e02c405f8ecf02ce3a8aab4c55d080a27a426a844f00e6155c2c38c6d0b0a03fc64d955509ee0edc6539301167a02fc0589568a60348e43e786f9080a0d548d692c5246e4c02ab4ce9702ce3aaaab3c34f01623a82ab2c5ef08a54c0635285bb26021a0c22986692ac303848685177aac245daab1c2a7067245faab0c7b5118a467a995c443010e497ca7f444fa4724cf40da94f901d2113c9958452aab3) (q (ReplayFast.packedGroup 6 0x132c2918bbd177e378cb314bbda4fe161c5de8b990d260edcaa183431c162eec58185f90cfe4af2701d5010e7a59c42a2870b0e420a841a08ccb0996148c70188931162598457256718b0a59c2b19c8b3116249c44309632ace30cfca80c34717850b7e9fe82df2ce14e06254924885bf161460284cb16ee1c84385927f0b0e304c5f58693076e54049c082df1ae335c4420568fa90e4be2b38cb7727fa0d3460c5665a3de1f4c2f95633abfa0b642f053fd8e7a5a449fe85850a8a59c42c282a12c654ff6b48966527fa5a3ab52c56f24555996b4f9690a54721dc95192f8861f0a84b3288ab231e0cd4187566f866a59bcb3156a38ade5a8619a919aa7fb0a84b4687212d3e15bc9fe569f8e165a7c5e196630e3622ac8ae876d0d2e160c5cc569f8e165a7615083352cc622ac8c79336ad231c2c2b7969d18265a7c60c85852d215a7e914867b153d5a765bb927f18325a64b4dc8ab22ba2162b4cd3d5153d5a5e10d92f6ad2b1ba4ab28452acf719fcb3d56338e7a1514b46963322555a3e39e968ea4571a2c915568f8a8a59c29fec73d0a8a1c2c569968f27f95a4e8e585d0a7fb2b9456984cb27f9194e0eb8652aa9b2b7c5708abd2a9a16145695671ace22eba6f1c8b110c2378c5de86a50e6a16141118bae9bc718047e38585175d331639e85450b6e378c2918cc4ad231cf42a2967118095a3e2918de2ac071c2c3059602ad1b0874199966124d60c32aeec3fb2bb925863858960ad1708240f4568983ae17829fec891112622f445893fcad0f16ec31a8e0caa3f021ca8f54a18d4212a4a5085ed08995a1634b91748cef02741cb867710c6206c3e28113085a578c2fc95a3890e568a921c2972485533ea678184ad07056c7c64491868e12448c15681a60205628bac151068e45d43b6567f85061aea408c811093d59f634b876cacf7186c36856798d360fec43d50978ade0a04572867b27aa22cc45887c5106a578c9bd824309d6139c62a81c5013205bc083838f080a1a04a1782c908a233841b586cd0b86425ab3bc3332c9e4a02b3ac29701fd59ce33f9186acc715bcb3153fda7fa1d72b38c523225559be455915d231e51dab36c6970ed559ae3489222a5eb0ccc10e867b25e959a633d939eaccf088c45845d583fa1752b32c75d2cc619bc60a5663866a1d82111c71f0a46132c93d886109f2088c7e3566186664fcab2fc8b123fd02f610280bcacbb036c05d565ba7561d72b2cc56b23dd595e45f8858ac331cf42a29119221a148c1cb8cc2a7531c2c5a3856b23de4ea4b0c5655a236447c39f90f2a7531c2c5a891ef0cf24ea44585653814a56d4045855aaca31e8caea86d4ac9f49ac8c0564d955e2b9433c93bc8ba757342e9564b856a1c0ab24c0770745591e01d803905a14ea617583970e16202441a93a90226071439f82c9020e13c2b22c73d0a8a58e466556439f1e453c271913cac83075c9114227a4be089c2ad563fa1323fe40c490488ddb1a64b1f464f8c16518426f87408c931924376889324e622fca3b46498c9e1922b1fc697166148f6351923c813f446c88784e31ef5020e04180c5013d58f6356923cac77055c0aa9210abef4c04afb56398a46446ab1bd0991e56063c7fc5635a1363e3c0b78e92ac67148c56953d189660e9a26ac15127a10c7618e8668844f135426b82270cd1579634084a92bc958c678a8fe7031e41f2b17c4a908021142b16c3ed062d58ae3ae91ff0cf2313ab14d1ff1821587e291961e9c7f05ec71f43c18782529aaf7d57307ee57bab13c6a5075558961f78316ac4747542a255cd807a00ec17a45d3ab9a174ab10c3fb2be9587e1db84f8ac3b12d434085732c371014229561991622184ae056178e82137c2e253af8b6e4ebab0ac5cf08a1584ea7f80a4ac23546c8c344b188a612c422a519b85421c3c8cd560f87c65502af5c70f099657aa8cdc4cb2335583634184508737170c1cd560b872e108ab04c7310755581e09784eaac0b1bd437d8756a3371cb48cd56038e821364a305601809601342f145e18d12180438e85e08c97192c21455ff806200d427755fd8c021c743a155eb8b6e57aaafdc0732995089e1158227005557e62468422abef503c0ac488189ce20e444055f58b6e1a4c4454fc78e163f1aae0c70b2b814dfe265937ea1ab1abc86a55f3803e04327e3c71f1f8d57c603d95ef80f218faaf6c48d0d71518e346860b0cda0e5c246946128c61ae2af5c72911254d9e0e89366abcf1a9439a852a8ba750bcaf385d2abd3008c0138158896312c41d355e787e20e8aaf2c40108a5471634091c49f9f419477d818f1f9d578e04e867d048557861fd842aabbf3de473d816f20e9577633e888aabb705ec0be9074abb3050ca05439f8e2e0e7a224c435089219a2aebd4ff0145575607180a6ab87195432f844c870b0e141d4530387de0e9a811d0232b8605cc98155d38d1e1aeaae8c7310a55573e7869075031e3f7a1cfc683230e0e7c2e955cd839600aaae5c38507455726a7f8606ab8f017c416849eab8b174c2eb83e507061a0c1d15303ab86059c80052cfa6064b3c0b981771c55570e7a181611ea1570638f85230e89408e8328f6b02b6408a1e0c04d078200aaadfc0e50bdd56f62438456910b216c44248bb8cc2199433388baab77180467755b9812a021c22955b788ae) (ReplayFast.packedGroup 6 0xa1e08382c8850b0a1418f82df0e161cf4143835306a22d642b782a319d619bc38b82a706721d7445992712d12339c3018545199656a429181151ff10a8e16f828706a60c7c385873d054615146658523022a0d4c1a88b5906723312151c31f05be0a1c1a9856f06a22d641428717054e0ce43018ce703ae2d642c18c892b5a02c43768ef3287a07aa143c2df061e0d5419d858505460efc110870b066a0a1c93743bf8b0a3212187c31f05be0cec385969d18310a1e93988b72cc50a16142831f05be331c1a9835116b233842b78287054e0ce491d830e850f1c2c675868f0c160a1a187c68115ca02942ba925318a90a8e2b78b172d422d1a142c70b05be0c7c1df828506a60d445ac8ce119d6182c2b7868f050f48341418ae4850b0b7c53b83550e162b7c44f82df067615bc55e88b310c60a140a8830e850b1c8438589851312304458b8c150c1651843479397241a1d04ad0839505460a1414182870a624a5a1dfc31f05be1c2c39e8cc706a60d4419c8b5919c228cc1df85451996148c08a8cc595ca332c265856f066e086c2c591191fba15d4a449097107d28ce34e8ce72b2621ac3c093d515c90efe663831f05be0d4c6708ae506720a9c18f82df06a615bc1a88b59146628d438593d5066e086c459867724e23154ac995a719ce50f439c8de3294e0efc6624de396b2086c8f3833b0b061ce464495ad0d3602c477f825b05ba0744ab88eb2998f29dc2c2856f05be0d5419d870b190a0cd40a8919b19864fb45a34c85980a32144589698990b49ec9e94adf8f022af62b796632c5129de18f82df06761c2c60c960319c1288e0a8931a8c93086c14182408c0716ec9cc431f85be0c7c32483510c051bb68a385551e59180e39082df06761bb445f927b0c060b7c19d870b0ade48ac9e98cc68c071c8416f833b0e16180c45e87810ade48ac9f746eda92e54045aa46038eda160c642431f85be288c1a8831f2a921c2c53b872105be0cec455860322ba1db42c186ec94ef59649c88aae94470c7c16f833b0e165524b4d96590ec20cd45ef431f8c920ce4b1586490e4229dca8088bf117a49ec3c0831f0e1615bc9c88de2863f1c84a8088bd0f020b7c385831f157a2b7c2dc86ff0cca288c51295a706552af63909501117a1e0438586a10ade1d749c8864715792b7e26791c504320c8c2c191850aba4e4455ecabd25ee2b7a18fc4cf0b761a748e2831f06464e648c2855d27221c5c56e4a7785be19241a8872106761c2c2b7966914ed58e62b7939e8c931da439082df06761c2cb1c82a12d1a5a7c56984cb0c9158e619d856f2cd22a7a324c3350c91580e1509602ac571c8416f833b0ede586645e87812c2315bc8ff5603866a0544339931a8c9f1c2c327554d81fa0482a50d4a10619550e199935d294349ac3b253fd8d3a59ea9d4d3d324f6595a9cbc66f0e161d745a988b31162218c4309602a6f7088453b53698d1655f29a9c115073f02c47fc811b1e550b7e1cf935305be1cf419c91d91516198419b94070a8a58e45d75353873e2f0c38d839f05be1c2c9af8b0315161a6433d8337069e486a1cfc2df06720e7a559c66f0eb9194e1a485b70ca50e7e16f82a7064e4764330839f26d215d42ab94070bea55249a9935f29521c2c559875d11624dec0f59106a6f71cd48dd957f04461c5ca8d8ad318860cdcb0c536985be0a9c193839f23b21984a0385f526a6196c9af94a90aaa161ca35877f2afe07acaa6856f066e442485f82e31fbd4d4e16f94a9073e4d7c93f81eb118a0a9c19385550bea15bc88352ad8422474a883d12d1ff60b8c86750bd80e60a726f1d3d315a5331617d82f9250e01fc25c86d496a716d49a991fe89930abc0aa8326873f0b7c19c91d90cb64d7c2648b53073e331457283372c89331639e85450e160d3489585232d4a331a642c68b0d2e321248dc147036923b60588f0489930b7c19c935f09922d6457283370692442a264c2df26be1c8447684c92ce123b616f935f2752180c385856f2cb5180e39088b1115649ec8ae950127a62d1a264c2df06720a9c193815523b2198432d936929524d7c390870b2a86157448d96112a010e7e39e854505be4d7c19c839f19962d645728523066e0d24883439f85be4d7c19c8717054e0c9c0aa9467239617d48ec866126d216e4390870b0e7a0e7caa4857511da1cec3019283069654042648cc51fce430c95688bc91db19fc30d8de2873f19fc38b95cd11da186c2e8804d073d246e48d93fd0c052d4e2dc82df06720a9c38b94a9273207ac5a98b5915ca339c19b834921792d4e16f83390e2e0a9c193815528ce0714a5485b9273207ac8ec821926d21c8438588ed2a9215d4301858306965404ad6964d2186230478a824d0f8a4dea476c7172b9a15bc3019501118222f49388781272223b456f9397073d180e53b8b53069a180a9d4c72105be1c2c19c94a12a9258ac455915d2a024ea459354a185be0ce4153832723b2199c32d85552942162ab38c5830dda55243b59611917a1e048ff93d515b9550e16f94a9054e0c9ca0086ef23b219849af872128d6160c2f686ed294e1dac0f588bd0f0215bcaa1834b2186075c8ff8cdcaa8747fc5a8550186964f629fec73907814e6626793989c0708742614de3ac2217425dec02502b10b7e9fe82df0e1659c4701833f175e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c6778bcb15da075c34a871d0b6e19ec10d93d5116622c48f39271111649ec12d922308be32342c183be85bf0b7c19c8b5b052a091c38b94a9183607ac27c8bcb15da587e0eb8337218113e614a824705be0ce4a5481eb18365afc16f82950e2e2a3419c834f09f1306e16f833916b60a5438b8cef18360d2c5e24c1b95ce13e619b910a85bf2d6c14a871705be33bc60d871b0d320d14b0f876c85bf2d6c14a87170e0a5ae461082df050a1584b5987172d750b7e5ad87172d72308427c82952d76091c38b87050de65af42ae82df0af246145f6914721095afe1a5934ead7b44b491485730cf22f82b5cc7172d722d6c65b56b9852a0d14b5c56bb86962de227ccb5b0e2e32dc27c82850ac20cec14a87170e0a1c6c34c876d117a1e049c89663154113e619d8b5b0e2e5aec6108b7b0e36489445f927b09f15aee38b9461178a2d6c38b8cb706765ae6b0f922496b72d6cb144cb98b36165c09980d50f1d2d6eb5c8b5b052a088418387170e0a1bbc65c92c506760fe2b5ccb5b28c214b42b087170e0a521c5e24b5b835614b42b0871716b6596e38b87050dde0d4c96292332cb52d6e296856116f2166c42b858524f62d6ab4dc339064d0a5638b82952d362d8438b8b0528c22c6499dc35306724ceab5ac68124795a6eb5a82950e2e5a6c37796b78d5a1deab5ac717052a4d7c1aa8cb696b751849e98c0689f315dc60385790996148c27c83b717d92d262b99184852b0a5438b8b4916b64d7c3828c1b0ade5ace914867b15412d6e5ad961f917a2d763c0966296b71c6c382876d0c9a0fe25a4c29526be1c5c1a3834d16f12cce5f6946117350a5614a82850e2e2d6c38b871b24c622fc93d85770af22d2459984cb2c3d0a5638b8b5d052a2d84b4cc1ab12b10a565ae82952d315ac63408ab0852b1c142b0852d290e1c7438b969b0d221dac14a8597117e22f424388610f0214a43ae85f90cd64d7c65c86a3052e1b4ab4dd35f196d5a6638b969896bb1c5c5ae8b5b2d332f14a30935f16f52d7638285610a5a521c38b86ef16b9521e38e866f0c02522a5aed1a516b932e660e9461178d2d765828b5d28c24b141a98b188bc319bc2f094870eb932de5e5946118412ce6346868f167132c66588cbd0bfa32da657ccaf1971308e03d80790c721d62609d15d27652fbe3898bee9813189c36b4bfd846a10aa2afc48b07f6157a5f7c69f0e5e22a2327c71b0c9d2dee5bd8c2317de16146044bef97de2ff45518c130ac21c3c9e788550f025a625bdcbfd1546304cb4d88ab22ba2dea4acc5610e1e14b438d895897df2a8c0d58c12954715ec611857718122ff42bc8bef0be622f43c093d515452dee9da8b7aad5f0fa41e456ad866e563a985c11501623afa93bc08d02b122a633f86272a1a4c2c45486cf24ee1d4ab55c1151ff55aa622e8ff6aa2b0fd4a8a56a7a32a523ab50c72524895a7e249866f0b2e499c3ae569d8e361daab4dc5610e1e5a669c88aa2ad235a445b8425d840a06fc12e81e2ad234edc5ba56879046119ab3ec11f02321ccca23567b87aa493ab38d0872132138c7af40f1826203c46f14e4b9c9605f47a9566b880212a42264e638bfa075c731532984524ca2325c64b0d7158ae340962aacd316e4b4356638e1e598a1cdc3dd0735576e0b795daacb31c94b3e53cd8e224f32b2bc7232cd559363879658ac5f1a04b1741138e22044a952c70925491efe01987beac8b1a043684cf18bfa33c2b13c355052e0dc2a47c3f30981469e39a9626a34712d422984572842100ca93948e90ef06ac0a88877234e468ab15c4b50da958a62bd8284ac0704547f455c5a3965712aeec1bf03d5569e105837884931cd41249626aae3058c7485569866a4cdaaa1c045008213f29c0d38123fd51863859460aa0319ecaa14423872e108aa40c4df1f0951d603984c0a70317f49c04a23866a0cfc5115461866a598c455918f266d108e2458422a7df21e49cc53ed8c16425ca3a9398a75306ac83f533785420cfc99b53998d1a124c35c52178a5a22c445a88610f0614a490b8596a72f0fec0e647d18d4a14acb1381d1075a096c23288250fa14e0694d8528a65b47fca439592a5a30a84968530d84420c3294bc6a1090949be34b95dca4a7121c2cb44098d42102279ec1711e7947ce19a9368a3b70e3c2e44cc7866a331a8cdd19b030205e4727519ba0fa05d474150978e125202617c493092e30ba2e3c7090cea171a644c4b519113f7635182789dff199c13c4cc78e42331a6f1d32d0211331e38382a2998b1804451430f8d424e02151c2a10682500c3af82a3061d060e0c187f899131a049214c8582d2395a5a3c35906e12b7e35d86b92ad21d0255ec37923b60dca53bc4b50dad28ce34e85d093130dcc4c2c29706b122062da8397110112461a693a8877f4f4c66842df8ad62f82142c28505be0cec38583bf06aa0d4c5818b770ba619ec54543bf850a0b7c1df870b17861c6c4c28b7709222a2a4c2c32f06760d445818a8b0d3219ec90d43bf850a0b7c1df835316ee0d54581822106761c2c1fcc3352cc605441fc43bf850a2f0c38d82df06760efc1a88b030d321db445e878127aa2a2a1dfc2850e7a2ddc1df8545175e148c19a911a8ba715bc98643bf850a2ddc16f833b2d3d0c7e33f87170ba50c3ea01921a854722ac326918f23e5) (ReplayFast.packedGroup 6 0x2bdc33b809d232d174e3e8857b035e0a5433987150e0a1bbc96291a506761f6465585d316ad1f6637791a50fb21f4438a87eb168621dc5d547eb8e2a06bc37792c5067646943e882950ce61c143f585d316151fae0d786ef258a0cec8d285850fa20a5433985b50e2a1c1411285d316991f663e8857b052a16d438a87050b0a161c5cf8c7d18ea089464347d1835e1bbca49857b035e0a5433987150e0a1bbc6008c170ac24b142c291a50b0e2dfc19d8c0d163a2fcc29084cb022a1cb405884fb107a211441987810f6a13ac3b2817103411836265852109cd0f066b88500835f06bc38a83c1197a1a2c30687d12b4a1c5460082950ce627fc50187050eda486c45e832f0f0247fc2ae9159029e15a40bc8cab03b215e45a1955918e91f4630681af0e2a0f0465e870523e62eaa3dec33502a2486c373931a8c1b06bc38a83c1068e0d3c0ec8b4289930d3491543c1852a58440d7860d0d161c54455915d0ed61c9c3928bb7035e183434588ab22ba1dac39387710676498c38a86f50dde0d1c3de833924764d7c264832529522f3c4b1866107811ef638a8b7e8c1b1ef43e888ab22ba1c542bc860d19291f46b0882948c1b06bc38a860c8f7b0a5438a8673035e33a4a2988ab22ba1ef464a860d8d2e18343b547bd8e2a33a40d782950ce6514c455915d116249ec2b0858319ae1c944ae8b8f240918363938bd287fb1a2c3b841af8e2a06bc1fe8b3f0c1a15ec643460fa4ce4f3a306c1af167e0ff438a829518ea15848ff88b50f0606ac9e7858518f90ff62c38b3e844b132c2908c1a835f1c540d78b3f0af633a40d58715197a2cfc2bd8ce90ac20a548ff88b50f064f3c2c28cd6835f06bc14a8673167e1c541128c010af6305c249945305cb464445a4225a6762cfa0ecd35f180106be8b38b3f0e2a1c140d7800d0af633a457985612a0106be8b387d1167e1c540d7883b193906be34682950ce616d438a87050ac2124c60f9453116622c445588b510f21f848c787830d7a4e642ce860f0bf618340d781ad03b216145db41d990460cfc1509501051a1f643f587ff0f7a0bdc0ec83151116062c1fe83bb08c90766150833f0ca2089423181d9031e0b928b3c7d1167e1c5441d8b428fa32cfc38a916724461f442bd8caaa4470a5433983430e0a174a8b3c343052a19cc38a87050ba632f264ec57b16ad1f46249868d052a1c5c38a86ef01620d0c1108c9d0bf21f446574c9d8ce64e64443878128bd307e249945324ce462260dc2a1022a1cb49884b5f822a46a259fc715198233ec14a856f23fe22d43c18b3f19da06ac9e78cdb0b0632642499264967f1c546608b3f18521bcc5af856f0ae615dc2bc91851932336c9af8b6d228e2f5c2fa930a96bf1c54660829518d20e5c2b58cfb0cda593445988b110c6206c41a81132bf217e42fd8c9919f24edc66d87cf0a4215e46764b3f866a1c5459f8cfa96bb0d0c2e94b3f8e2a33042b787150e0a0a5433687651156463c99b8bd6966b15ac08992b10ec923b69ea81512c9d0a5638a8717052a2f2438a82950e2e23b460f82a119661c1459a8cf30e4e0d04b374b358e2e0a5438a86ef166a46945af4b358e2a0a5438b88ed183e088419e8cb30e0a0fe2476c717052a1c5437a935f06722d7c1a48b3f19e60d4c2c38b35191656b44764b3f852a1c5c38a935f16be32cc91788bd0f024f545754b35866e2baa1dfc72705450e7e0a781792ab10a5638b8295073e32d45d383bf167e0d2c34c87210e0a2b2c33d833724350e7e38b8295077e2cfc5d387150b0a161c2bd8c9d0a8a31bc65281150a4e0e7a599c6a323890efe38b8295174e0efc41dc6ef23490efe1df8cb489230d5496243bf998e4d7c5fd4295877e306c24888ab22ba0efc38d876f052a1c5c41d83bf069a2c1241dc491115645741df871b2765124638b83bf0aee4f5456a849115190a569af82950d520efc38d87170dde2cd445888ab044645743b58697107615f45994b35877e0a5435487170dde598c2bb8579180e2fb42f98223117d1f261f5820f0c7d0efe3e482850af60efa524c66f28a51f2638b8295077e1f24524852d0ac2459c5ae8854949314b42b086a50dde1614603822310ae459a41dcc0728c22ec23e4c52d0ac20efc0d5965a877f1c5c3828a49067632dc91182850ac214b49af8b610356166c429883b0f561f24142852d0ac22f2c39083bf0b36160c42b8855191a21843c0869b01621d14a2981a10c8e2cd2911c71715da4f545e588b124f615dc1df4a49852a1c5c37a86ef244630843c68339064e198452452238e2e0c1c65b4a4995da1e34117833929524d7c5b08a4909922f2c1e08349066e33442fa9478a3d71b2433451bf86724d7c34e8379036606c4667940b0592472c29585e30c4646fa667c5a322b12d6e34c8221068a0cd48f5966289f30114021965685bf00c401a84f0852b13e414a86990e360b7c19d876d117a1e0438b8b5b27aa2a325adc4f9052a1a6438d82df06761db446092710e2e5acc0eb968916b612449118ccead67124466692238aee306eb4c828496b713e414a86990e360b7c19d876d117a1e049ea84f905be0cec14a86990e361db445e87812c9a15bc34c871b0eda22f43c088c124e2479c38b87050eba191c12a88af15ce0a04b5892f90bf21b443508abe89f30b7c19d8b5b052a)) (q (ReplayFast.packedGroup 6 0xe166568ca30a4e47248ff42c5981e51845dc42bf8ad60fec14a83970ce606bc8ff94630f9e22cc4588863103620d408989610856582c2fc89c1052a06bc089839708261c5c38286f3070a30a489d873f21f20afc162910f02f63e12614c51f0b5a13c40b790869383076438b85ed0dde15dc66c954519a90e1622c913d0bda0e1418b91450ab601dc22e92271e590ace0ec89c1188206bc1598be728c22e4a4e0c1af138258a44e0857b186d270638a89c1035e163414a86730dde161461a85450e3e149c2c38c2b27da30f45fed2c5185630d41aa8b8526a62c8a4e0c1af052a1eac45886a50dde088c0d782b30b0a2f74a308b8685670acc0ec89c10af656224e0c56f18810ace0ec8c2905662adc4e089c3188206bc14a87050dea4d7c5968f0718ce1a7419c8b9322b248ec3908bfd0af2167c2bb8c330182313419b80b10a463c2a5fec3390656196c142921723fd0ace9af81d918522cb464e831918822ff40d782950e0a2adc9ea83371166479c7838c67056615d488e42b3ab6a0764596821b1382270c37986f10dde15e4619914701624d6c70b8281047246fc1598eea9e0f182c34782832419327661481d9193a2ff46268ab7066e0ce4a3d8b92993b07646148ab7188206bc2bb8285073e4c549ea4c29993a06bc6148294993b1a940d7829506a632726b8d26723fd2ff60ec81af052a0cec5fe8c410d4a32768ff88b50f06501c2bd8c35161230da5fec1d9035e0a549af8c2917fa2cb2614c57b050a0e7c98a91fe97fb0d245c947d188260e5c3e847cf8a4618961cb964d0c4a1f3a5cfcafd05e12e46958964c971f0d2c9154b3f97f2331c5d24b378c1657b257ec61303f25682567c6810de21bbc34e886f238a09743694aa3998e2e8a1cfc52d050907660d7839f052a1c140ec86730e3617f493188c1117e22f443188610f0220deb0b91fe83b306bc14a8673073e1c6c3829639073e06bc38d883703b20a1455188bf0ed61a5c34c834d0af22b3a551c39f052a58641cf81af0e3620dc0ec82850dde1dac34386970d322a8c111834d159e15f45ba935f16012b3e5b8935f15f92a8e551935f069a2c1a473c6970d322c4241bc335035e1c6c41b8294917703d40ac439f852a06bc38d839f066a20da1cfc8bb073e2a6a45dc2950ce60e7c38288bb066e563c5b948bb835e0a5438d8333106f4bb4455915d068e1dba1cfc8bb06724d7c0d782950ce6076438d8705106e2b24539834f0d32486c1a788e511ce15742bc9159073e2ae241bd35f035e0a543398705106e5ab457f48378d320cdca4141d98ad2076441b88ba906720cc92a48bb835e1c6c14a87050ce64e7c1a7834d26be2bfa41bd699035d20ce41b88c283b307649da88bd0f021dc414a41d9852a07643ecc8bd0f021dc62b491fe83b306bc38d92630ed61dbcb3686410d0e0d1c0d786ef16e60764458945283b32dec43082230a5217e4b4841af83b206bc8b481d9035e0a542b491ff1156457438a93b516fe1c540ec81af0ad20a548ff88ab22ba4ed492a935f1615174e3e98770835f174c38a81af15ed1f462ba913c8f5719cca2941af83b21c542e98cc1052a19cca2987ab116a1ea43c181af0ba61c543e88c6903b233042b0840503564ccc19b838f18d21a042b084510132061c271859a8f571c542e987051166218c14a86730b8a17e445581af0fa231a434086f50de60c3c95e8c9916da02c43d5814f230a0cdc0a88c29067256b41958f070cc210e436747ab8ba61c540ec87ab17ad0c461a183108f571eac1a481ab033d1f4638a85d319820a541cb81d90ac219cc382964d116622c440d88350846183464c858319b507662e9871503b21f4457b46778ad64f5433b88b28fa31c542e981d90fb231a419b87d08fb31c542e981d90fb22bda3f5c57308991f6638a81d90ba633b40d78c8916da22ec64c86f50fb230a419c95ad01620cdc5eb86f30aee2d2466d85f5022a3aca3ecc71503b2174c67681af19122db49118cc083b31c5438287eb03b220cc5718bc10e4e1f649af8c1714fb0ccc15147d98e2a1fac0ec87d9106706bc41988bb0e2a06bc53e8c89166e1a643b68727173d29f66448b3706962e7a45dcc89096a1a0438b86f10d423c2441f829b117617b4ae4962e906720ccb2c87150aee4e145db4833867606bc3408573096a1bcc5a4840508a6113438b883314fa54b436b4a7dabd2549a419c6810ae612d45a495b9080a114c3c686070cc258aa3eccb57245e2f020ecc1d90fb21c545718cab052a314c1cb856b0e2e1bcc2ba8337013a39ec88695b5070a156a3ecc71503b232ac14a86730e0a0ce453e8c1715c622ac8c7918283b31fac4198715159e0a5433987050ffe1f643b288ab231e1c548c181d9168656949d94833852a1c5441988b30ffe47fa595c5a30ab529f6197856f0ec920ce3f588330fd629f414a8673103615ac1cb8863279a2cac0d787050ced2b1624382970dad29f614a81af10c6044c2fc8715167e2b1425686d7052e29f434c919f15252cfe38a938515252cae3288bfc8cef0cdc33b483390660a5433987150e0a2cac5f283350eca22ac8c7918315692cae38a935f165648bc5c848338e2a1ffe2b78571187d1fae45e8781052a47fc976856f0e2a1f6619b8ace8fa30a5433987150ba633042b787050eca22cc40d81af072e) (q (ReplayFast.packedGroup 6 0x55b43118379036201fa176d12723c63c5a152c385000e0764152857d18ed0a9600381d909e60e142c68a09140a0afc0d787050912123c176800703b20a940d743ff8e0a0aca176c7410e8604dc16982ed17590e160ec8007057e06bc3828cad23e222c44308385091631dc0ea85831945075638f81d4870b06bc14a870503b2001c65691f11166206c2b2867307fe463463b858307090ffe0ec8007057e32b42b2839108260ffc2ba90ed22a61b348a543ff835e0afc14a870503b2001c65691f11166218c1ff85c687230a540ec80070ce60afc0d78705197e0e4465691f10aca125c4598863103621e42e386bf0c960ffe11c8ad08723076400381af197e0a5433987050af231dc3468b37110e0b163c082b38ae247ba152c72117590a1e1f583c68467101434086d508a2071e0448606836f15cc202862508aa12dc2f74007852a584414381af000e1c8427581af000e1c8415f88b110c23f1c0db82330b06071a119c68d03b22e820e3c1d9177106de0d788b310f20afc14a8673036e4e6414280070e4222c44308fc703b215dc5dc41b7835e001c39086e5057e22c44308fc7106a22cc43c886303b20a5438281c7046625ac33986bb0d72035cad081f70b8a0e5401983ab256620a424f852d036e1d22119c5312c0e1d220e3c1d9035e158414285770af231fa0dbc6730d761ae406b95a103ee0ffc2e24007852a19cc15f87051166218c2e28391072a568401981af116221847e3887911560eac0ec85b52c2e1d043a18529073e14c426c8afd16a606dc15982c5241a1ae406b8007038e127c119882914424aca0e3c7410a620e7c7e381c70aee2882003c6730d722bf400382a507ff54fc3f68b9e846715f43f541c78d72035c0198adf0f221df43dc83ff038e08cc43d47eb893e277494842c5856622c443082c50fd50ace0d788b110c21c1415f8741073e3f1c14381d905650b160d794610e0a0afc3a0839f1f8e076434788090afa0b149af8b4e90131a3459c935f17e91fae14382bf0e0a06bc45888610e820e7c7e381d909d61a345d0857d177113ae0ec8bd4856715dc66c4287857e0a541d582950ce60a1c15f81d9035e1c141598c630e3a1f4414284eb10ba227445588368fa31c742b0938089d7216c0ec82870566318c15f84eb0aee3132275c8a30af230ca23dc1bb046110a60a88312850f06bc23d838f0cee0e7c1428295050e199c34086730ac2514c45a878324a610a223dc2bf052a1c143e84429889a10a4228428788f60afc0d782950e0a1fac1cf82850ce6514c2b088b31162218c41a88612b4214a43a481c50dca0bac14384ea8fd70afc14a87050cee0e3c3e8c6730b8a202445896108cef1a0433b447b88f61c1414a82bf0d0219cc19792ed1166218c2e2838f0cef12d4312c4050fd511ee14a8673057e1c1419792ed1166218c2e283952b4200cc45a87831162218437881d9035e0a141cf85610a521d2438e872115fa471434e8a59197110a633086810112181cabb43ab9722044a15fc1af052a182c0ec83ab08f6319c2fe8cf7197e15ac33985f92c9a1f3c4598cd910364edc64b8423057e0a121d5c47b052a19cc0d785fd03b20eac6318cbb0ad610a4673839f28a618944598cd51036108c2c18c9288530a540d785fd03b211ec1d58c63197617e43828429192612b436b8af1052e19dc10d8b6688530a540d785fd03b211ec1d58c63057e32ea1d5c3ab0fa210a2437d46117411f4623d82b30af20a540ec81af057e1f3c2bb8c7e89cf086c33b442987560764214857918ed10a623d82b307f6076414a86730bf216d43828ad10ae2027419b87651166206c8dc8429158a2d121d5c4e708f60acc0ec8cad0aca1c5c377869d0bf20eac2f6886f052a15d489e85c30be242ba273c7170dde1a742fc83ab0bda11ec15982950ad61f4223dc1af052a184c2fe860b0c220764379840508f633dc65d868109ce29942bb8b490ae615e4b4a8cd51926148c52b8a5919ee104c4e080b119122d9a532c295035e17f40ec847b19ce06ac273c1af052a07642fe847b197619cc2738c9d19cd139e0d782950c1607642fe847b19ee1a0465d84050e0a15dc25a857319aa113429184cb071e15bc27388352cbd11ee14a8673035e182c2fc81d90de61bbc23d83ab0d4e1aa434e8c9716d632fc5328d711dd615dc2b9914719b202c4291856f1dce169c7944eeb99d632761cf8561193935c68c28b490aba35c2532c1af052a182c0ec86ef0bf211ec1d5869d197e29947758acf97aa51846134a65835e0a5430581d90dde17e423d83ab0d3a29940d58cea94cb07640d782950c161bbc2fc847b07561a745328a61197e1aa45b586a7192e195420284130c2618442bb85732d2a33640588523138316342b781a703523ca495985a510521294792447b882606bc14a86130c1618440ec83ad138232fc5308a6517aa51846138acf0356069c0d48285256615e423d882926be325c42084a516d61a6c058882308c93bae0d782950c161bcc30291849ae333ac1cf8c9da466514a567c1af052a182c0ec89c1075a2b3c19b8af4959f06bc14a860b03b232fc2b786730e0a1d9445888b524f61e0c23d8ceb073e166a23dc57719b21c7c23d49c18bf22b3c0ec8295090e12d44e08cad185315a46b8926493830a5433981af050a0e7c2b091c928a5) (ReplayFast.packedGroup 6 0x2f4a41dc7c9197a4f248f6474999f61bbc3e987488f931f2411f4837866608741a288098d3218423f5c7b919f51f460a8877c8f9315ec67d8579192a1a5c2bb8cd70e4a2bcc9aa867b066e52423dcc34d17a51df619a916e8e934d543b04717a7c20dda377c85917a51b96912921311351afe1f383c88d270d5494442a58e4a1db211fcae30cf608fc60b821d066a2f0415295968c8b045417443ff8e520ffa216c8ab0ec50c461108310884b10b432284248c9716ec2dc863a8c2349b430886e122e518463b686db24d917b619995808b8f0d04a4b452b8cde1d7a20ac72728ed0e262f1852b0712564211fc23f06721054676835326d9105611f8339247e2d5c34c8415117a1e0457193d5195514c610781ce89f70ab4116832c882b467c5e043959ce20574834423f8a62071427d8319064628bc518815502ae48441ca8ae306a60d446768bc116ae1c9c10d85c7082a027462985ed1e1233a43388283047e304c3e045ed96ae053c6439147016255640bb85551e19105627d835116ae2f041a98ced06422b8c20a85ed190e5a5c67280070c0517b62c1841582ae055427d83190a6207141a891cb06a6171c20a8b5717820c8c5178a3124222b8c66485f5022a38d42c5952d1e123f2c1418ce8882b2b8c5ab821b1782053c62995b51a1e19f48b68e5f082a1f04737967905ba321c71a85830be9171e19b8ae2882b10541b18e4d1c6a04540c78cc91c2e160c060453189f60c64294c155000e519a27dcae3066e0e5419c910a89d705e419c8fd8899b3f840c78f0e87ff1a4c8fc4395a6be2d5c1a48bc087271a7c92342df810e00aa16bc67327bd0a963878caa852b0e7c676852119b5081e003803b00720b3a005c0070596002c16841cb839617c42f187c90a55080e101820683ab1cd435291a72b8a14aa0d7c68f0cde1d7445991e70506220c9b3920c82a704549e14007835e07540a98007052a1c14b1484cb0e3e148c33987ab0ac22d4c45988b1116a218c41a927b10c21e0c1c082df2a8613ec7e395c10c260b5c65c41538726054a0c3c69b016255d20a9c1870dde001ca498152830f054c14a8673030e075400381af0e2e1c54382857b054a2d745ba42a5a8c21c8434f8285073e15143d587d10ac222c45bd88610a5217e48d392170bda1a0489d839717b9054e0ea81af02a60a941ca8bb4854b061c0ea81af052a1c1415282850ac23c1c54e946115110e467818fd7031e41c20c3c1d5000e06bc3778391258a061c1c98b0128c20d4c58a43918722075400381af0dde0e4c5a58bb5243a0e56a308c0a872716140034391852a06bc0ea860b0cda0e44152828507fe1eaa1c8c0070af606bc14a860b03aa001c14287ab1162218429487210b0e16145cb4381872a18442e241d98d3e49220eac4cd072206bc1c98381054a001c14a87150de21bbc0ea869f09222e5457f858504421a6c0588545174607642938bfd1e5647ec8e241d5872207545d444cd8722054c5b94391800e054c1c981af054a1c541c885850a8a13ac5fb43918e0a0a541c083910ce6133459782212b2e0ccc55c44cd83aa0e4c1c884cd10ee2d02266c007072606bc1c882a50e2a16142a284cd167613ae293941503564262266c705052a001c1c986ef258a0cec15086730442122619a856929410e461c981af03aa0a940a980070e2a1bbc1aa84910b0a2ffc2a28c9f067e149c08a8fe50bea054481c42ed82a246a20eac2950ce6054c00381af0e0a182c1c981d505da4e642c38be883ab07541c08393035e0a54305867315720e441ffd20b273107561c981af052a182c33980070e0a087419992ed2b2e22cc458887910c24e640ea8b950b122e8a1c9c153054a2fe414a86730e0a2b2410e83332b2e2e921c8d3ad05290e1643195a08703161c00342ed8c16222443081d50b0a2fda162c1510ae2459215fd26b25d90a962bd800683b316d433a93972611061e41d800682a74cec003c00703b22eb414a81d9000e19cc15f8705035e0a9462082c505da4bb445988630b8a5684455918f116221842da87210e861d0457e83db030e2d149af8c89180632b415081d511260e041cc880710021ee4446915f02a613320c3c1af052a076400382bf054a310416282ed25da22c443087050e421d0c17586731166218c2e2838f2b420714455918f23ce1bd49688c0306720b240838ad1043648ec0c3860705020d24b17935b18ed061e37a81d9000e0a9462082c50d020a5433982bf0e0a0bb497688b310c617141c783392b420e1456888b50f5219dc65681ab030e08e486c43858aba51aa162c00703b20bb414a82bf03b2001c97688b30ce622ac8c78879175a0b145a2935f266e300a162ccbf15a25634b3f42a58e0a0a94162889e854b06bc15f829507fe22cc43185c7038a22ac8c7800703b21c141528ca30e3e1d0c1758bad022a0bb499b8c0306723f84a5582c885db0cdc56842a5870a163414a81d9000e19cc15f81af0e0a13cc1528cbb0e3a49f43a081370ae247fc45988630b8a0e4c299884f0fde2e7c176932d16890bb614a81d9000e19cc3828488854b0e441c2800703b20a9414a8673057e06bc382857d175a1c843a182eb05da2d14244d35f18060a8451142ed800e07645d68c771416281c15f87170e2a1bd412380b106920bb41ac83392b5a3c9c79784bb097a)))) (q (q (ReplayFast.packedGroup 6 0x2dac2fd8b60864b07bc37b86f10ea20c9467b4b6d99f22f5c0eb8b6c95ef1974332836706b609da192c5bf0b7207bc32b865d0da20a640e786ff193a19941b083250de21b3c37b87511b4e383457b8bd31bc208f46908cb705f64c9c64b4cf796d23832678cd4d1b212da65b485b90b761bbc6788cf687c3360c1f183e11bed360e9fb8e009ae316e42de94ba9a9b36142ee8d9899db33b47064d278b7616fca564d118b7616f41e48583078d343e2b4856f195932de65b8cf299f713dcaa04cf59bd2170c6d14bd38b7216ec5e98cb499db36ec2ee8df499d3199437f85b90b7e1bc46744a5b92da296c0eb893099d350041954c979c1a37ac2e18da699271c446494bb5976a371a64ac24b1b9507be17e85bb0b7218d410a8ae30c7632ac1fb83eb079e1acc64a85bf03ce197433286ff0cae1b54298836d06c252f419281ee98d32e4c6208c6928c22f9a0f7c1ef09470cdc19a8aa883df36846c58ddb1bb2367c6d68dd7026a035402181ef00be128c416845d094a34b4a228c9699cb541c8db4cd791fe24044be4cd587ee32e2612cc25199305bc0ae8d34997b08545714cb98426192a57bc5b90b762bdc5764c7f98fe1d92655c65d0cae0d9c36a4c9d8cba195c9474c958b7216ec10a8c94992f34446ea841d1bb132561f8863a992719cc59a4c87a986353263fd29b24f931966838d870472360a629cd4f1a4e063c6b44c25a5ca34da60bc3f70c9507962dd85bf05320a5c0f24c138cba195c3684bfd9b3a170c6d84af795ee17f45784a6b94b617f45354bd3997617f46604bc19b1e360a5dacd3b09c637025d1cda71b9608e46904b9f841202aa5cbc5b90b762e5603b80750c712e4624b8ae4850f16ec2de828696d316ec5b4860b0bf633e25b4c5b90b7656ec6794b5f8d6e372a5abc5b90b7e56125a9c6630b72195c2de83ed1673114c1d44b378bfa59a2597c75507ee3f42585c0fb29d12c061fb863895fb5414579c3f309892b16562823e95c70fd43254adf8cb6198436844d3800e591c2694ac5850a32b255ccab9202605ac72b4ab982c205dc7234a2394463d7c0bb8e2e944705cc5114a6587e64a9c2a74a5f87e64a3252ed2632426595a52cd0591cae08e48334a31850a08fa511c17d1cad1f2e3e187ca9443426c8a78595229528266908d4d02de366a4cdc9791d25265614289e6931f41dc0bb8e7c9317164c2c89148930718dc95d88a292fb18c4319807e92f3426c0b7815d1f1e502c825497591462dea44ec707290d1dc6399854e8ec3019403485468007000c4bc889d00ca01a4960445f8d420134023840124a1000e001870f12f9000e5048003113a262c032804d009601a428f87712d3e2654313821714660e3c2a3897d16f6117c4188853115613c42cd81710ec1117e8ae845e8ee315a44c5445fa4c616144d142519d1e411c0b18f8a8007263c386804d0096147c3b889a312ea09444cd871b10be22fc43087410bf217f40018b7a84a31164031889d00d20944262898f0096406422f8b7a92eb116444e858a8ee31164031889d00d20944262804d008e27745bd87710e5e16144c183b71e4602c4248890a8ee3227403280690b0a1532128c98f113a262c28f870d04a2266c3b888b1115621848ae885f134627745bd871d21dd217e34b969c8ee31dc44c74251931e0944025901916f6117c386889d1316147c98f897503b21a042fc885f10d6228c2c2898290bf19cc386885f0f0217148ff838f0aba516222fc89d1316268c3ec926284a3263c33985b5113a262c026804b008e265434684931442268c5118b7b0e6217642f185f90d524e64793913f2196242c443845f04a2458a511c67324c617ec9f788c0944322744c589950926263c033806913ba2dec31c85fb229928264cd889d00ca01a439e854e913b22742b7897c93bb1a9439a9600913b22742bc8978913b16942cf889d0aee260c08a89349383063c845845d21212276026804700923fc47fa87e988ba3afa3dbc61f2c11072609782f70fd21e6c3db810900120722446c07921792226399947090774be45bd41d58e2618740ea47eb869e55623e4c04d2a751ee61a6834f16151d26153969a8ddf1f240d586ef184a18143a4883b0f720d4c2c38c950fd62da48a380b11e2a0d245e947eb8dde4d7c61247b999f61ee43778c250fd64d7c5b4483b8f92158c65e47eb99f61bbc61286050e92053c5e98699270e45dcaac8cd70b0632523a4ca5d14be1bbc61287eb18ca1f248c29159197a5234197856306760d4c3a447eb8dde30943e487eb06a60d4467d8b6917a61a649c38605233e22fc93d81ab1112160c66b8115240a32f23f5c83b0f921bbc6128605035622242c387ea91132bcc04e87c90ace104c2c68c95097e122c74693e5212120ee3778c2514ba297ca468413107656d405284110c0a156a41dcaf3013a1f242b386ef184a18147414183866202740c191808ddf20ec67d83470dde22f48b8918315e521ee92e95b304b5216e1508b5e9077161c2c28cd717a60a8419f8c951076074492e87e324e20ffc67a888924fd20ee64a887b0152054442d8b690d5a161466b8bd326fa0a8419f888924fe09fc67a8219076e20ec18a488990b60d545b4487b90f60874579487b8b0a335c5e982ed822a0a8419f82ec90771fd493d883a90b7161c64a87c910ee) (ReplayFast.packedGroup 6 0x37aa6abcdfb08ba37ca671c5a919c534b62dc85bb1a59354e1ea953c9a5b1b347e84cf988a633e2692cdff09ee358a277c4cb09dd20a63598638894337ac33186fd105234b469284a09a9f16e42de94d4894335a401f80a90dee197433185b90b7a1bc4683802f184a05ac06281692646365c6c58d951ae20f9415e90891b2612146c883a92a4e36243ab845d0826366409b873f094134b64148d2c9a9b53143778b5f9c1a2d7c6fe4d2d9bd6497ca60807700f653ca692ccf9088e156a688c755197319742dc86570b7618d465c86d499f316e42de83a899ef04ec9e242df809203ec16f48299bd620a4674c3ed2981324669b8d9702fa341a645c0e9109705240da48299bd6366c41483e587ca3442414c82910962d4e91c94c09097168ca60806916a60b7c07d8d66905316e42de94c107524c8c03b807b079e48e420994f30b1a37d46fe80cb08ba127c414884b1c0a04ac27b8e090ade14ca2fdc0e1036912862dc85bb1922322c2fd85ff094132de07a8cb699c705048f04cb7a98201ec0864c958dee1bf4024804d0a39319617189049827011c9c94bd787e6537a220c4410ae92f460a283f30a992e865bd8c0d076e2fca5cfc5b90b76338a5b6d5f3236d2dae22087a296d3007ca1d46bf8b7616f435f4b6781b606d259bc533073e14da16fc5bf0b7a00dc16f40ab840a09940554b358b7216fc2984b2f84ce4a82384c0850c0d079632e865703ca1c245cf86d08e131c2432b92bd248625ae1048ae28e131bdc3788d270e11227e2fe85fb0ddd1efe674818903163492384cc950ea50c962fc875283df011c025827e836f07bc6e98709036e0b642dd85bf16ce06dc19d81ef064a383432e86650b7216ec64a8277052e2cbc31a471d85c6355a384c70916da0ce45c081b70e3a0d0c586471d8e120a5c38481ef165e2cda384c1b7067616ec2df870903d62dac586470983de06dc19d86f70cba199432b86f104ee32543a986d1166d06de0db8b690e121c7419781ef0dee1bc43aa87530b762f444b4896d0b722f2c32e86570ce61c343df86d50c662d8c5e1896b1726227c4358781175a15843b2496b8dee1bc40f787530b722f2c38686730bf22cd45d6489f8bf225b425484b917425134451853f17711efe2dc81b717961c343398b690e121c7419786f70de207bc3a9875507ee17e439e85bb12ce25ac32b85bd17aa18e40f687bf113e2f5c5e18bad2a4e2cd43128b9297af372c6e98d9b1bfa034c099849b23bd227e2dd8bd10d1216e45e586730bf2121ca4292ec8f7f06dc5b487090e3a0d7c6f3471d8dee1bc40f787530eaa0fdc4b685b90dfe16ec1bc81490f7e1c7431c47bf8cba195c36a80e928991c265b481b703de197437f86570de21c2459b86d10daa2b8c38ec20f05951c262dd81b717a216e45e58bd70bfa59a46f3835f036e2f5c5b4865d0cae304c36a8c9515c607b4107871d065e16e45e587090b762f442fe81ef1b96374c6d38dbb1b36381406981330ce64bb445988630b8a0f6c3df471d865e16ec0db8bd10e3a16e45e587090bfa147c3a0889f0f024bb25b4c1b716d22db60f786f70dfe16e42df86f118ca1d4c1098b6c98cb1bc42dc81ef0dfe16fc59b829916db073c1654b378b762f442dc8bcb166e2f5a0dbcb6d036e2da61ae8de6965f1bdc2dc85bb0de22cbc3a94af18b7616fc10281e694d729ac6c441b78cca19740db8cb7036e2da45b681b719ee0d441af86650cba06dc98781ef0dfe1bc4a2282cf29b62bc40a88aa918ca06240ae8d0299ef0c940f786f70cba16e432b85bf0de214c43a986d12cd133a66a881951a5132de13c8c95064a38325b4c32516d12bc665b8d7504e22bc265bc0390b7e16f404680f500552da632e866504ee32546f2432583de1bdc32b86f10bf24af43a98b68836f0c942dc8b610ce61c345b6832f14fe06dc5ac856906722c7c5a7c2a1038b0874a5041b7836e0c945b681ef0dfe1bc419c82cf0aee0d64a6d8b4f022a356a0dbc32514fe16e45b086730e1a2db41978657038a0ce458f82a1043a528418684890aba15c43fb8b59165a218c92f91db036d32562dd85bf17a708240f34b6d96da07bc37f86f117a63564a6d82cc97a707bc6e686ff0b761bc416e8dad236a0b2a5b6c325066a2db46748b1e96db1bfc1d7833715512d1e6a98d650bba3572578cd6b1a9e0b746b74a6ba96e3612192c5bb0b7e091c0f58dbb14d60c940eb8339048e07bc33286ff06f20caca4f8af11b7e09346964af18b762bc2535c325048e07bc33286ff0b7629ac52d8b4706ba0d941958b6d17a52bc619b8af097a737346c4817129c6284469e4b6d8dfe199419581ef0de20b7499a94db142235646a881751a0529ae2dd85bf16cd0c9653585bb0b7e091c0f583251b752d1e332878c94d729ac15085bb0b722d1c197930d0fee49cc93888b725f24bb46774b4783de0c1c1238b6d168d2bde3868af696db1bc40f786ff16ae0b2a5b3c1eb1b752bde339848894d716ec2df824703d636ec37b86f103de17e43a982470b762db4a308bd2864b2dec0eb8b1e83df07bc70681ef0cba195c5b3821115ee0c940a581ef0cba1bfc2dc86570b761bc417e964716d21b3c14d83f3250e29ac5254b678da20bf45b44af783de38346938af706b60d9c0f78c9d16ce2dae6dd8c951bcd2d9e2dc85bb16ce)) (q (ReplayFast.packedGroup 6 0x153c4a2833f0f4e45ac4f147a780da004408c894513fe149c08a83551fc90f261e487a7102715ec11f47a7879201b403882850afe152c40994610f4d204e0368011023a00e401b89331302148c08a8f3b1c72058c7d147a7807200dc4a585230e3b4124ab88f8c879301b400a80710b1a153c1e485870e3a13cc1e2881328c224fc3d392cd12ad1e9e29687a6902701c400a84f3078a14b44bb835524fe26443d3c3b722851c7638e916b13011c76a30858512950f264b1806d00d6004400a806f00e20d548d2927f0e6e46c452983c9023a2874290858713ae0edc8638fef05c64482388c3b723d90f86339867b11dd0f3601d803d0cd60bd49d5427b92d2281c5349461133d071633d81c483b71c448f440ab8096011c333865f04fd016600382c28013002402c87a30186026e8db865d2655016668180090186026c02c80ab07520e3c32b93db0c4a246a04dc0c307520e3c33186fd0cae1134a04855a80b3340c00493e507520e3c32b86251a06030c0da805915e2002468180c30cba199432b807b00f20524384836507c209fc367829c80b3016400486fd0dfe026c02a8555020901660048d0300b2076c07a80c30cc6050437e8b2b0369076e37f85b90b7e1bc402a809b2b0a0dac16540599a06002402c805501570db404dd4dd1a56032c6e240598012030ca97405788de09ea02ac0370b7e16f460940099a42033c1e68d0919fa33d435f80091b8635540678dc709ee02146c380c319d2033c0628d2b01860ea41c78d3b176a058c04d8d6d29ee1164913400999fa342467a86bf1a42031404280c307520e3c2dc85bb16a61c740048af106da35446948d951b3236146788d9105c613dc6c68ccd04ce2f0495082c11849002638e8d21018a021400480ab06da34a2004c71d19fa2d4c6848cf50d7e021402a805900ae0ea4535836d1b2a36146788d9106fa13dc1dd87a7102600240ed4a6b8e3a02141b68d508e3b33f468480850e3a2bc437b8b530de21d5c67a86bf16ae53142dc85bb17922f3c5db8cb719f11c765788a6b0e3a359c16e8dba8e3b2bc41b2871c99eb1bdc37e8cf50a3933f667e8d209a130f34061884b1a0702146cd43cd9a420f342d28cfd81a237f21e6cd2101a21bdc37e83cd0a3a15f413d8dfc879b348404283cd19fa34246858d030b523542685c5a91b2934261d4838f0cc6195c22a85af1b35340e2c680cf018a021402a8059075216e42dd85a91a52361c6c88b5301560df427b8cf10776311c666880b072e211c2994cfd879a3484068808507520e3c331865708a2364c6af8ded1bee13dc2d18df7075237e421084df18690f3669080c501a216ec2de86bf079a12046974cf587ce531a674c14103692cbe0a094f2810b0334063808529ae33f45978d032aca06246824b2f819a021459794d716a634740638cfd0156342c6748d150bba34240238b0b19e934261d485b90b7600ec51c85c31a1133d60668085165e031c67e94d71a0a063468982672b0d02166c180c7010a34ca674c47304f50216ab28084996f0ea41c78cf50bba2ff2042c0850cc61bf4a6c855a84f716ec2de827a96a70fd46964b3986fa0ee2597c0d31b9512861e9924e875337ac9918deb0b7216f4a9383a887c31bdc3788d1087530ea41f08ce883eb16e42df8dc92b0a07d21f2c0dd165d0f861f085b90b7e56146938dc887c3349c0fa43a999d212841f083a90286502c6bd818929b635821d4c3e11bd62ce42dc85bd1a8a0ea42238da11a310f861f08deb0b7216f41f283a91bd62ce46b884a10b2a111c6d08d1687cb12841f0859519d237ac59c8d710b7216f4a6894d5028635e40ae8d1687c337ac2dc85bd16a637ac59c8d710942343459c8deb1ae20f846748cb707ca352469e84a1026a0bac6ad8d4f1a8e348402f882d02ba348c6a095d91aed348e6b88d230286502c6c04d2388b2350c69a84a508ba1adc69192411a75353e6a78dea9ab72ce46f585b90b7a3684a6a8d209a9334f4250813505d637ac6b885b90b7a53041d4807b088e535c6a3805f105a127c68b815d02de35e26a3c031006600bc6a38d009a7b349c6b14d0d8186356ca6b80852a450f961f28dea996f343465b8d1c9a1b37ac6a78b3899d337ac59c85b90b7a33a468694d51a3934366f58b3919d21bdc3788757094235c42dc85bd0752111c68c8d171a1a1cfc2ca8573047d33a66748cb7894237ac0b7815d1a9232dc6bf4ce9894237ac674816f02ba34f465b8d6e99d333a425086f70de21d5c6f58b391b42368c6a294c100f6502c0ae8d7a9b4737ac39f823f0b7216f42b983a89af3350ca058d7899d312846f58b391ae233a4a688da182de1282674c4a11bd62ce46b894c100f6502c0ae929e967337ac6748b389a8f34241608d0c967337ac2dc85bd0cae351c3318b389b0703540698d5b0e1237126a3cdeb1b06530403b84a10bde36846be815b1a8d36860b081731a6936766ff81731a89360e6c1940b24bd363e2dc85bb0c16180451d4d739ae605840af8ddc9ae735f40bc8d729b07557c6f54d7587be127c94985329ad713dc1694d63808a010c6d94d259a4a37c26aec1331ba1356e06a92c89ab3329c2fe8ca499f33804a758df28e3b36ac38e8dce96a7104c1d444a18942366c6f58b531bd635642d18d33288a195c3318cf8973f2e7c11f4d5999d2) (q (ReplayFast.packedGroup 6 0x17b628385468b8f265451744198832281a273c039006e416a26ec02d0442087446944198c1617f45274015805a004c00a80710b021a9439a857f078a529a18fc16320490a8e01d803d2b9a175c33595b080c30a8c26e80610756139c18f92f505061064499431f89ce0eac15184dd005a0c7c48444e787560a8c26e8061005a139c489890912060d04b5244e78756018433784e7073624ca273c2a309ba0184345834b2afa2374663838111f51376382870f0e1a0bd44f6441985460184337868b006e00f4917834b118248ac43c855d2b7a1af2151c3ab05450f3638796a48547018401683cd121a244c484964d1156457415143cd80c20f344bd92f112661c3c5c743cd80c219bc1cdc33506ff0d1426e42a38b8e240a030c4e706fe104c016806107560a8c1e688d2863f24fc48142a386fe104c03083ab0cf21a6415188ef131a086c199841885470dfc209806107560a8c19b870d25ea4bb4455915d245e24ca030c0610022003c00a831e86ff0dfc1cd88e489f31a743db44e786fe27e2151c02d07560a8c197827b07c2234c97e84dd84422022151c03900760b2446c82fd05450e6e1bf839a88330d1430843cd923e2424481870d127d0e6e003802d122626ac17a89ed0e1a0eac97a897a86ff0dfc1cd83cd0f0e1a0401e82170e1e00b448189531272139c46c43cd805a240c4b186990e360f343b68345075624ca1e6c963006e00f445e88c30f021e0cb2689390d0219dc2028a31073e4bec92984508737256c1bfc37f07361bbc66383ab13250e6e016837f124a48bc45e87812c9a58441cd4381807200ec3fd437f805a0dfc1c0892b198e24241d5c0390076001c19c918a870301bc016801303c61c3c01e82172032247c49186730f0e196c340890d11a615ac49f922912120cec3c6437fa45e22f43c0964d07021e1c9ea837e870348bc45e87812c9a1c3c01c803b000e0a8c33d893f27224fcca29855d065e28c43f9918b12e10dfe34088e08547001c01c803b11f6331c13d918b11b909ee19c88dc846b49143e98ab2805b0eac2b783ab046a09ec38784c9075600b411a827b0e1e2acc151838106fe22c401b803d1272236404e88b927363a1c68f829f12961374392889286ff01b401c8037007a15cc22b96431d2616c44bc42a384f64d7c151894d22d224ca151c3ab0e1e09ec264823587561c3c1c0827b000e22e49af82fd0df608d43a982a306fe23dc4c983cd0ade1f3a1bfc38100da01ac007806f00e21a8c14b87870c3e196c8d882790af202ea151c381000e0bf445c86fb046a1d5428f939b053e0eac387827b007a256c97d894b042e322439284cb12a6220449c4235a6be08d427c8932846b00ec1c082fd00720b24197935f07561c3c13d8727046a0a8c46e423587561c3c13d893f06fd00b61d5870f070209ec11a8419005a4e6c49f84f984f645a44a6402d846a10644bb802d07560e0445c829f0ade0ccc33d83ab0e1e09ec3e787651162256c4a582970e4a132c4c08892883308d41d5870f04f615bc19a8419156622ac8ae85c711b110661d5856f0e1e0e0432788f70ce61e1c3b286811162238441a839709de13c49f188ea846b29a411a837e873728f44dc871305e90dfe1d58381000e22e49af82fd0bda1bec4c993d50f0e22cc3a9868110c617e40898970846b25dc016c27b0d1619ec1d5870f07021cf401c8037005a00f47178f851a9608f411c82351ef614ac7b688b306ce0dac938887911163dd47af88c906fe10640fc8133019a170c1ee839b100e200c428878b09f2185a4c0c039006e33fc11c8d3892ef00e401d8f6092c3001c992493f8e4e29f217ac03b007a1a0c17a48c98d161aea3e7c34106662d3a3a2c1d12031193e1c0803d11de085c47b45ed870200f4535821726be264a2eac3371c05136e398861f0ea10f0e0ae815b1c5d0eae13d8945276a251445e917111ca09ec2f68a38870309ec4ff8a530786287433d827b13fe1c1c38d802d09b623249af8933043a598445988b11156218c430915d07020eac49c874512b61a2c305864f212e1d0c90681370ba90eae43185b50f9e0eac4b0926f129617e44ab93b7127d1d1601b803d2c5e217c49f44db89b60cdc50e44db84f627fc38d83c30b6a331c38392ed116222ac8ae84db0e8a224c265935f1302160c42f89768e8b0bac14f820689b727fc1e1827b25da22c4430871b0b6a331c383927d0e8a570426d8893053e4d7c0038b7b0c06260226dc039007a136c26c8f8487872f3c4588861116621e450e867b04f627fc383871b007600f40378071000e4d7c609942f0bae19fc34185f90c7a1d0c3a082eb0a3e081c37d8701183e25ec4c989710a461a2c35c8981091a0f0c4bb4c1f826e00b466389451192256c297868b0d76175614585d4982727b44a9946113192f3e4ff8707143a2ed633d83370ebd29ae9af898c943b4d7c46e827b143a27fe47d867b12c60cdc13d89ff0e1e563a534d35f11b9294e4a28cc714734d7c4bd43c380da00441e192d4943b331c46c4a078c0228e24f3c67f05e9278e33787628793401c76f8fae84f709ec8d683c893af19bc60f48ff82a2060a1e4ca0712d24d7c4cf88ff0ade1c3ca80427ba6be0f2413d49919c523d540ae8f448f4f04cc7b843c9a6be0f24008800f02b10f269af83c912f615ec4f3806d00e2) (ReplayFast.packedGroup 6 0x1240da848f1fed122e0238f26874b122427884d9003a01a420983a50916137420994d31d1e108489c44dd808e1372278c4d9091213c44e745c1808e01247fa8f25031e1672278c7d9276a250226ec4e91e49136624484d90ad21372274c04d229611748a244dd80ca018c00c8017008e01240da8159035627d226cc48900ca018c026804709d213644d381b50ad206ac26e908b08ba3b9a26cc2a7091216e42b2867909b2162c003945512821c64399834d273e1c1c4ec44dd80ca018c02380491fea3c940c781b521211366244856500ca018c02680470092122c7fa8f25036a2702247c18f212512264e5848913d102b61fd848f015a118a244c01d00d228c426c848909ba0e9c274c6832c36139e0318017236d137603180172a8d122600e8047009201a44d883a30ad612241cb8a25042e28b42468f25031e3fd226cc06500c6013402380490ade06d477389c11f7112260268047226e3c6c22e913488c3003c11687de861f0c3c25484010d4216f42dd83a92a4a0e3c24294452c5d106600786a3236a1cc42f8800711510f860a294df07c21ccc2a343e1828a50621d5c48308fa19a2167c007059d0e762859344827b04f41c0c119023e146ca2340118d0213e480c85bb25b25254008825d239e5272192c00f23410c4e17780bf01761314260808f0d463bda17ac00f2a290afe91c854c85471cfc748427b86fa0f441ce4207883a53d20dec02f018a1e2205bc07700ea18f204bc00f0df21d4413e8215173901660a2805880e30fec346846080df093c12690c280db3bec778824b1e2901ae7bd816f1cf9018600382ab05a100f611580b7012d00ee24b848d17d500e627886df09d100de007807f2516084c3a9402d8cfe189cab34015800e0d8416482cd0416004e0de81ce80231a0434e84b30c421b3a007c0610756004400787b7133d003e008829f040e001cb23836706b601bc016801303c6003c01e85c1075600dc01d807124fe18ec00a82a11212266413d8b7b0bfa075c73190a1047242d200ad2fb007a003c4b18011053e081c003964706b649fc4ab82eb065e1c343398c7e802300f43868673005a00e4008806b1206088400a8343294101ae15f8015866a00e2008c039066a00e400882eb007a018497688b1115621848c7806b00da49f415182bf002a25a215fc039007a4bb4455918f00da22c4430801105d601bc016801303c61c3496887210c221d0a151c02d12464b444ab406d801e00b449592d112c501ae007802d0b8e15844a292d1122500e6035803923fe00f201cc3ab1266003c4cc8721005a2424030899f00220bac037801303c600f438686730b6a22cc458886324e22184449959316f6579c2fc85c50e8e13644bd4011801e00f43868673075601840168039006e00ec1648207065e1bec008899f121224cc4cc827b00d63c1c3b2899311664b14938835d06be564c5bd8015130e06ac52c406b875615bc4bd4011807600e4164832f007a137400882070df600ec01c82c9065e01bc016801303c6003c01e870d0b820184038833b068624bc481892b258a249431f95e725da58cc4914011857e0c32007c06b007a1c343398061005a00e401d82fd11720b2414f832f09ba003c008892e801f0bf445c86fb001e1acc01e85c1000e00b4036801300de01c49c187530c7255fc00a85ec801f01ac030802d054624bc49284dd001d0a8e035822100de00b400981e3007a1c34339800700c20bf445c829f0df61d4c151901914c6256c00a833d091228aa151c03d0b8201bc0388639007600e417e82c9065e22e414f806b044200f4386867300c2003c008d2ff25de5282007c7870cb200ec01c82fd05920cbc45c8701053e01ac01e870d0ce60eac008800f25d20cec0ac92eb294101ae037802d0026078c01e870d0ce60eac0038061007200ec038899f121224cc39782fd0ea60b242fc832f00d6264c80c878716f6473497c897110d615c49d3406b875609ec016890900c2267c01e85c100d60044007806f00e21acc141829d0c7249fc00a835f130e05640d584e6807b0eac003802d00d600dc009803b007a01bc1518909131a50bc17a85d70cfe078c499897111ba0a744c982830626266430e8b7b013a075c72e4313875600b41518909007a263446e803b285e19fc4c982830d1e001c2eb85f905ea1c1c978920c85471fc401d803d07c20a8ca1788ef0666254c96887f724e621e445b92c714861e1c51e868f05060c92151c7f1000e0a8c47782f511b2238418988fb066a4b44935916086272364150803b007a001c2eb85f9075600b41c0861d1f7d0a8e1f087f104420ccc15188b9053e10643478283064a221c8b887810f860c4c3b1816b04850c9645c86fb05fa001c19286ba88330ccc3f88419067a4b44b469273116e1d7c3f989ec85470ccc3f8802d002601bc0f187fb110e0a8c20c833d25a249cc45b875f0e0e1fcc521441992a619fc4ad42a3800e0184036806b00de01c4359868f05061aec15185f91496290caf384188ff745c43c092d10ebe1c1c4b147f1805a234c26e8333005a240c3f8802d2cc2244a1f0c03b007a19aca1783e08fe700ec01e80070bae17e4a17867f0dc21c1c98686ef0fee1874938895b25f2293a3dbc2a112d1193e74f8f6304a63da230bc66708a11846030802d125e17e42fe95e71245)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c487834b04361db446087c51241050e92288bd0f0259344e240718ade2aca028c62704d500e62128305066600e40288951270a22fc4f587230e1e013c348872323fa177c2fc805385fa1d62028c3b70aee283a027c0350062147c29d8a0f099647b49ca84ec80730ccc2128039076e17cc02789430e261a4439188c124e2177c2fc88c7117a1e0445f927b106a1c3c26595ff23da5934907855d0a3e24dc1d08302809f0ccc2128039076e1a4439185f3118249c42ef85f9117e49ec4118a5d27361c4c182802f0062116c027807100a226a4466868307421b8c8c38e891f0e10f40a1913f0d6e439c469891080a349ec26584ef2bd5013e2c6805300a21864415884d022a013a277c2e10a01013e02780530a0213fc265853888b70d2c3f94039a736116c4f0851f006a00c493188bf106a15bc01c445ba7361a4439182fd0eb225242fc8627142e19bc93188c124e221e42ef92f90d72245c22d935f2bea25fc10e88e8884b10942bb8a1a884b00d401889fd0e1e15e44ea857b14ce17cc45f883509dd0c163e38867124e19cc386842510ca20e442e915d066600d401885770af60c14277c56f09dd0c1648b886d143d0c0e1828303117224342d949278ce6109442e915d066624442bd886d140923e619a831090cf0ccc339842510ba24cc8d68867066a23ce9af899c90cf457493147c78ce6109443387c711f200bc01988f312430cdc12248f3843a086c4cb935f125117262bc89cc866723cc33d8337005e00cc495875f11661f14122821b124208745bd88ab22ba206c4998a370666274401a83a90b92249c4da8683080a48f4b1e8955149a48c452b49338ce64bb49588424925f00bc0188151299e0c42493c02f006a5782215c3050eb10cce4f98333136a19e4493802f006600d4387856f0eca22cc40d87c5085619444974333866619ec479433393e61c3c2e48333149a1a8401a83a9238a0864493802f00661d9445987c5125f091447945c98ade27ca212c033006a1c342e44333924e0ccc4da866f005e00d42b887631166206c21284970af2289a199c92f16f619bc479802f00660ccc10e82450f8a22cc9f989f2925f23cc49788b312560cdc295492f92561f1443184010cde00d41d480330b9228dc3419329124223cc324c02f00661922495c70f13e5249e19b88f2801f003c52f4925801e2c2a491c00f14c9247e007897c8f93003c3e4491d801e2fba36cc00f0db1244e0078cce8813003c2044227801e089a486c00f2355242600795989207003cace48fb801e567a47bc00f254d23be007924a91d7003c8ce48e5801e5262470c00f1e3d2376007948c91b3003c9f344d1801e1342469c00f243122e60079040915b003c93448a9801e4c5a449c00f255d222e0078b62910f003c8ab4881801e4a1a42dc00f22b1214600792148057003c015407f801e01fa404c12b1ad5201e003835f06c6560c8bf82c90df60aa43a986270a611fce0eb87f28ff70cd454c40af8e1a02ba3f9c3ff242659620f4c1e9267e08243ac47f18dfa1be43798a448fd3003c1f992748fbf44140cd81931f751f6609584f708ba35d23e7c33f10b508ce330823287f31c3c1fc44a1808a12823e1c3492749106620c91ca857f052415f47b78cf61f3a3c3c0451aa5134e15384d28ee70a1459f44618e1e2d72101c0070405024e049846080e312340384751827606d23a3c13b29e50e2632f83888e171c2c9bf45e18e0e1782206c3d1167100f6206803c8d7719fcb584639800e4cd2308c00725050b2e00382ca85a3001c16842cd800e0b320a1c143028a1d62306c007254917b698091c68baf1a048d145c7800e56a22e0c4f328290006095800089e300d45e644e98ac22572273c00f07ee084c94e44a181aa1282245c00f2c76497a00ec047009a0074244848b09d2102c24295530d421a9c2738a2d124e2864647834f0ee622fc45e88350fc21e04278431182a20c42278c34f0ad213c437093a5001913c68f889bb089a0e3c30689fa89cf0074245804d008e102c24286a72aa613c4273891d145221b445e8781156615bc4f444e789ce122c27485c724c6230c3c185c1135e22b44d645c789160074026804709d2102c24286a7142a171cb5044f1803a122c02680470816121435386db09e228a492285c791861e0c27385c1136d13c6370801d091613a402680470816554c2788a0d123a21b41a788bf0fc24e944a744f18db6122c274924511861e0c27884e70b8226ba278c6db09164914461878300ca018c0da84f08b83125c2b385c089e3013402481ab0ad2422c7dc84f70b35139e00e804d008e102c24484e708a513a62c1801c89bb3fec796818f213513667fd81951e59123e0c58ebe891728d42b48a35003a122c35781ab0d4e0194031804b036a296c82e448b808e0134990801c8913195432c8484874b1a8c92182970cb64c3a00ec01d146a277c0328063036a06ac2b483a4803b13c4026848b0b8a0074244845d211912260238ee8874b011c247401d891213c424584d909260e9420285c509ba00740348593032248d445e878109d21a049f544e9a3fe290226ec4dd0b2613a22e2c06500c606d2274c04d008e0124756845d1f651376026804700921fa47f843a5874a1224278806500c6011c0da81ab135a158c247c4e91dcd122e245806500c6) (ReplayFast.packedGroup 6 0x44f24a8d1391d1e10848a5494d83f207f4851431f863e39b23f1c1d7076e1f8a4a5c1eb269d252684d81811cad222e84d81671ebd1a3634684bb097a222c192829906ed0bd60a380e905e910568c7915d05420d0420a4945800e592a41bc67b106d21ee9b7922e8fc702c434d925d10f61f8c3289686801f011c0074943826204d409b8f52927b198c32e84849273173c2f849378292151a104d1cb04121922499c5b50996306a497cec72002063c7ca492d804a007c11841db8a3e17e40ed489189961cb49ba45b78b6e1ca429084cb076e224441e91ec92573d1c803816f1c8524a683e8f8102b640ea493c1c103cd2486545811515a5245e08789f50312063c76a491185ba0002487c7270e461c945d9490d8b2a411a483d033206e107472148fd82c605747ab48fb81ba01fa479cf5f1e9e062479f48f1a08e056c7c548e9a0e243fc2ca90fc839307e40e448e58ace05440d5818291c7036c06e837691af1004353848489872a1c11084c291a3012c104807e919f1cc43aa48cd8b0e2a6245cc2fd28ca0b2402c937890cf0d1c433489b82ea391a03ec07700fa0a72444c03b277e305201dc03b17be124c5ec4883a04a411c35b904c90db036c48d486797860cfc60c41ef8cb619540f74865806a00cc0178e58868b0d1460c8bc3067a2d621a2c345162e0d2c5bb4345868a0d04581485d86920d0c1a78b8090a72c7c1a68af890870cfc1a68b1e907306942cd48318e5e4ba41ad87549057008c01482308fcb01f403c85468e571a5c3b69659244a1c9c5d946df8b860f749fa45df84de0bbc33445c98b9215bc56545c98fca2a8441585df15ba1724558857715aa15cc36f831906422a342e396aa8b93001c3f28aa110561b7c18c83210676172457688f10cf215c43958ad511f6180c3998ae727e22baa395c7e5154220ac0a785df15ba1b7c19d85c915da1c941a88a79151a4ecc08a88c30f66068c058872a90572b2c2ef8add0fca2a8436f833b0b922bb4478870f10560cbc42d855d0ae615dc5588ad50cf21c949cf482b95961b7c19d85c915da15bc9d888ab22ba48d455f858315aa205e392876e8bbf2b2c2e48aed035615842ef859b0a3e13a456a9389102d177e429915d0bbd205e2e48aed2d322baa2efc5c90bbe2bb23f2c5c915da1b7c19d87d08e5715e455f46df951a172457686df15422b2c3878335077d1b7e56586df15ba15843a48a8d0b922bb41a6855522591b7e5658a8d0b922bb4478834d276a22f446e85770f022b54b26811515623fa42fa8b488d7706cc0d886bb123e15042d886d88d7706cc0d888e5123e12eca4d468d897a12ec19287590d9a0dda2e4c5c90e6e1cac8d28a788b931cac53c8ad50af6161c56e8abf0b922ba434686bb15d6149c8d2873515ce0edc95a86010dbe382a35dc72b235a29e22e4c72b14f220ac56a8a8d0b0e2afc2bd8add0e5a1aec2fc88a310e2210c2e48aca8d772b543958a79102e161c55f83b7151a04542bd8add0e5a1cac53c852709fe210441186370d764af2395c8310e562b9a3e1d3e11fd11cae54681d70e561a542c2858715aa2afc08a83ff076e0f0443986eb0fca1f0a418c247151a49fc1a98aa104420a8441c85870b0a20c455f8ad503a202c408a95e707d60f140118027018204847604839951a2a8415082210d4a1cd42f181d110632a341a485870b0a2afc56a869b016221ea417c07503c520ae9668ae6902f46b4575480f8b3a499c3b145dfa76a2a32005c00b000e01e410682c3059913d638f91fd10c24ebc2ef84f50e811fce0e782f92b4d1f2e719818f1c291f1e34a96408f832e4455b47a98aaa0caa3c9c07b26711b8e1078215059d1b76b008a548c9b17e40e8889a870f0fc41c383a68c934934165464781b6203a30ec12b07aa13dc59b44d38672134a30cc1452a31172608a92048a730dc4277c20b059513b6398861d0e261d4a239c3e708e63f6a21ec1370f1d10ae8aa8484884f0a0cae9440388060e32212c0a5014e007c9dd433386a64ba2135c35326ee51f20c2c33906660cbc13588db030a23f48d6892f11a106160c286910986235a185c66f0dba5a820c2c02f0062191c110876311a222ac45a91ad22ba1ea447e922506160612135c26b0c9a087410d8907235a2674391854884d719ec017803304d61d8a1d9c72f0ea90c1671e8e9109ee3a22181c08702b109aeac582448483228c90985f280e304541d9919e809f038c14e4039884a0c1401c8071066609ac0278a470e26090495f8a1e848319bc4b382410e5616dc50284cb06050906120892d0692075c47e86490f96220a181c70f006a00c43c9883105fa47dc276404f86661cbc02787132649013e2c0857f139a27ac507870f0e520edc027938284d701c4135857b148d09ae2fc83330e2615ec2bc89db140a09ac181927112ce1c3c2db872b048220bc17e84cb1112287a181c8a30aee287a135c96713b617e4199892d01620d24453828311f9090615088f282873bfcaa94071866616dc2bd802f006600d452388cf14c2189c33f8051257a09ac47e89db125a26fc33d821b07f659e43e088170482568c213403986660c1421280390b9215e439188cb0d22050c4d2826b13a6491445e8781138a1c3c038426b8e26189c53b957b1102150c2154143805e00cc33c814313a6189c33f893d257a)) (q (ReplayFast.packedGroup 6 0xb747f9403b96c600ec8ca85ee80772d8c2aa803b07ee24dc382ca232c690ab6156802a80772d8c2aa87610e0a0d4c8ca803b0e5e2d8c521830314561c4ca074761a32a00eca048b628e0b46543b0803b0f5e1cbc5b1877b0aaa2eccae183ef064a0c5ea96837680771cbc5b1855500762e74b0d845706a61a0c516403ba35a161c5b1941b232a4a842aa87af0e5e147c18b8bcf06a62fbc382871300760d744e5403b94f22ac401d89b497df1cbc9924bcfa35a161c5b1941b0f5e451c4e247e386921f8a515c087145628b6af493029267021c18d8158807700ec20e8a2d0b2624cc6214bcd936a424a5d9d19528112e763bd855528412cfe8388fbb05ba417a4a9d27f12a5222e59f888b1f1e05847a74b638af62d8a5c8c1bf03c52e3e0ad817120612d8e3d78545268a46b48ca8587017e2a82575c115289d22a637886ff0dfa22a23dfc7bf18a5264e7048d9b02c23602069c0d3132529a64458a6915d52cfe445815b02e6412a445c88b202523ce4798b3f25bd2d760be817f1c812d3e0b181651cf92cfe479815b167305bc72349a98d6e44ba4cbc9a9132d2cde17182dd21ed0b667f48fc905b23f5a585c2fd059501be0378fa11da2066c81b406f961601bc75d4b0b833206547f1431787de0c5c2a3871325312bb67939047032a3fda26cc4d9209527d6133811092b7256c4fa4a3d947a252483b4aeba23a057c8254a39947a28e483a403781c600da574ca79110606244ce89d30d6e3ff2573cad520263eec0cb907e95bb39b474a86b71d1d2b5656a903f03223e9a56ac18d25cd2b2e7b68f910d6e3e2a55fc18b1e2d24ce5c48933186d2ade00382bd0ea52ac68a590ed0d6e454a4fccfb113f2062c0c48eb694af43b47b684e521c5256e4ad8a571eb12a864dc8aa11561256e4ad89f495633b5c0c78fa69543062c0c48ec0925f24bc546ca8d031606247574a8d9db206547d44899944622624e9c9d3204929f627691b493eb41147c4815b2121256e0b981611e9523c64789092922f29f4833448f92b6245c24789f49133226484d4a5b8e1a4c7a037c1971e2101b6037806d14b6436a53ecf6d02b6409253cd1bd20cd29ae786815f1da929a60b9817902c23d12533cfb903363b9a532d0791f6a065c8064a63804a26aa30bc65b0c2d2986991936494874c8c52f4a3d947a290c73d815d205d28f60af81791479249e8da8927059d287650e8a6102ee05cc71241c18bc655fc0e091ba944f289c7534a619cd605bc7b54a5f8cae198c22644558cae198c22a4013859a004c1644a5b84a642ca52bc1672019295647782cc94a736bc6c6499580822652527c06900ca152a526c2a9059d292e02280411f65291e03b80730a95256e48b8fa492af1c04167489991323d340ae8e2c912f225c4ab895b1c7e3d02522cc251a0e3324680815b1a09290e0bb81611c8128f60ba8e44947339540b49010946f5394518cd971b1605b46b4406f80de01b250ed065143a3d42517c13323b928b66178c81185e12346274a2baa8e028a4e5ca2d139628ac71081811eb928b6516817502e205e47164a2dabbe05cc0bb8e28945705fcaed8e5493973934aed8f548c17182c3008c56936326c44e54a2782de05cc70d4a1f81da541a048c091018128760be8e489437008404794b0942f2bec24b8b02940b0114021803f1ddd26ee4dd8a04941f41ac0fc9054932b01144ca49cb93963ccc0948f52940f01140208fec9377034c4dd4a059376035c0678e5293ff00c4019802f1c450fa61f491d093fb100424249e193c207e410090ac92ab0b6c17190b8879325541e449fb832e40124fccecd031e3e724f5c04113d526a606989a892a71ab492d43c98792254c761819b1f25265e4cb89a8936304b44d849f383ee07f4828499781ae265a4f6c9ed21c20f4487249ed87ba0f5c86f41bd837a1e64a0249eb808a010c7e149e1a14a07ec88049d1808227424ecc9d92042066c7ca49db9dfa40940ca8fd293b306640ca8fcc93ab419c77e818f1fa5274e83381891fa527163ef8f1720fe063c7f44999938a26624e8c03f1d5925fe100897e8f4f250c3d349cf9f46064481c49cd843a1f3a4e5c12f025a04947d547cb8f96392247dc04711f527164e2818b03123a5a4e2cf33032a3a6a4aac95312aa064c0c88eaa93830cfc58649bf85ba0bca4ddc9bb019a035473449bb9c92034483149a5934a3b640628e489373404c77481951f7526d6793818f1fed26c609981271e6926ae0e782ce93534fec9fc8ef8934b03340638e14933f3f5c81581951e052676823909303123fda481c6a52602240a098c12d0261266674c8f41031e3cc2115c22b266209e2146d3a30519265e0648ee2932b00fc75c49938192033c709499181de045a404c041101126367fe818f1e5d04c609881251f6d261e09381351e7526062df86570dfe0ed4167497f87c653824bec24b049e3a724bdc6812cd525e627b8a148a730be429c49778cae198c22842b9800e0ae43814971a17607c486b47f1abaa46dc34194fe8a2b14543f8496983f20bda4b3c20503c5258ea8782f080e31c94038489792ae05d444b495d8e7214724adc16502d238824abd2d7132125567cd9007031e3b2a4a9c953033206340cb8eac92a70f240c581891d69254613791fa883b254420e8e9308363a1a20ec41d083e) (q (ReplayFast.packedGroup 6 0x189c30f85f90d020cf45058cbb196a247c05784b91166490c9388b4525f22eb219ec6150d0214fc399800705fa1d4c29e89a3068612e48f08cd7067a23b21a1c53f0c2a1ccc687800705fa1d4c4d1870f0d02189c9218ad510fe0d0c4768ae495ab29fca808b0c90ff0d0c0a8887e93471ccc00382fd13461d4a43fc70f10fe4594554c6730b91268e340861f0bf2268c5548b7b1702247c9ea84b91166490c93892f9163d29860108bbc94b72cb46498b60940331546498ce091cb2b345308bfe90b30cec47246158672185402a832f0a3e21640d2805b14b62802530cca90cf6517c4558415175128065008bfe90b30bf41bb833b10b2296e52d91691951296e38783bf001921665ff8c1527fe22ac8ae885916f9280660a923327fd185619c8055197e343c1978c2702a22bd410e92811156463c8af8bd4856b2fa45ed8a5b17f500b60168713042e0ad430a433d86760cf41bb496d8c4e503448f433d8e9e0c9495e800312620cf44b648a9a2de2ffc5f8947f27fd21fe2b0967684db33b451d426985b63dd202ac58300a9097e2ba844e80ab01541ae836b06ce097c471850b244e21fc374801f29e22b5468e92dd1a3d097e285805506ba0dac4e241ad84be09a43344105867e0d2c4294055835a155428586b304da01545af8c530b0631843df40558d6609b450083f7172e52d403f86ff00aa54243714055835a15d4359826d26460fdc5008b97296a01fc02a8b6d16ce25da02ac1ad04da4c8c3598b971096142c37e86ff020a22a44bb80550f7d22a61fb94b50dee509c62988a893b34c1c125824f1de509b60d6855504d925a67c18e8502c640fa18fc31f1ed9131e81b8e7f02c63df2136c4c704da0524ab989690a1625461af88f391e625440cb81991d81254676b819b1f4d23ce78b8fe9032a40fa35bc9d91a1109b635b84c704da23ccab9813f1671172e11f8285186d09b626388f307ee55cc09f9505172209b41d18583004610ce05d8aa084db131c1fb81ad11e61acc5c895ef0b9655cc0a5837700f218f409f9505154210cc1368951017e09cc530426da44209b41d54b919722131c47986b32bde06b42ba8683080a11425c8c8f31a350eee1be83d1077509b61368b9096cf160ca0e4afd95fa3b3c0c78f9e95fb062c0c48eb891e7131c3a68cc9098e1ccc3a688f315fa2ce6a228aa095fb021c18d48f3835a23cc50fc555154123ce39984c70e9a33fc479808d063526e618d80870636023450f431ba81e056418d9454898f1acc4dc84c715f92ade0b18882937306b426395051096155466644c78a7e131c8f084c7137234a456e49b9835a1ccc55b8acb02c6155444149698a7e2d9a263c50b098e1ade2aa81ac898f1acc2638a7918a626e2263c6b3199a131c0c4818f18a63b5a21fc43f1671131e3598fa70316314c76041ad8d661adc0d68b5f172e0ea41c78a5f1c12497ca04950900b61c120d6c6b707520e3c35983f318fe06b46948455098d06b61d486b31b9638246cd966903fe02145cf81ad0ac2159427885071be91ade4b486b71a560fdca994d2b9a5625a469695050bdd34b635b89692ae605144454d2b8d6e25a4ab981450e0934a6070884a9a47536c3824d1f9c8e38f40cb8e849a3b3e0c7a781971e7d314e23b8c528d6f25a4a82884b0a16347435b8d1d12d254144258add156205dc53c4d1d92d2346e3598afd8b062bf268cc7072435344e267918492d325a4689874d199125a64b48d130e9e0ddc29f805b036a036c68ad12d1ff6066c7964d1398fe2ac44b4805b05fa0dda666c50b15d125a61af8733099e01644b4874d2896344c66687049a272a84a22870492d30d7c63f8a2a8f4f1c1c906401586ba0052096c12d0f4d19c60978968884f19c421348bb811a22ea20cc04b08313446092943e9837038460d4933820224ca4c8c125132117ee0a085fa930f04b44c34d0d8df20162492c04712491ef61a387bc81e300c40784cff828a505a63fc53d0d6633fc2c184bf284a31fa67fc58319fd342e796909b0316412a684cef51d5e065c7634d0386320dda67fc53d0d6650946308cfe9a03417c7e4818f1de533fe39980590e0933f61a7834710a526a64d49126999f05840ae8d1a999b1c0ca078932999314fcb3e4cb7a11a53dc8434c7fa6461152630c3f318b703a42624773847e1dcc5624c5381be2bca627ce1302fa3a6a57fcaff168a380c5894c1f9e3a0f5c78c454b87ee1d2c2a549f39ff644b40cb904a91af27cc82781f920c1182e3058c1e9193481c90488c884ef195432d827686430c841ac440191ae1002617d52d1395110e2218b5da9fe46da470c8e11b31243e01892f28d7b1a2c487945b0d7919b633686710b9110ae0b38b5c88031004a10842b08ad2ae655c8c25a1363a4c0ae904a983f318462d4c1ba99650ea609c2fd06f11adea2286b6945729e456581731561288e5118a2b1ebd288e0b98a2297df16b40da4bcf95ba2b2c0be8ab09673177c72d406b80d641da1e1d2e107862ce47a747618ec24322060c0c11541269606989a4976705d40b88e2e973b412c7c781631d252d8e1f98456807700eca848b62899b133483b4a2d8d06586a4c6c98d213900ee2bd85450af600ea35bca79131a275435b8bcc945705e47bd4a2382fe41da01dc03b0d6646542c38af2936b031c0668e1c8ec3) (ReplayFast.packedGroup 6 0x2b4c490898b02ea38ea472c337066a2a7a456c5f50cda1372454c6c114ce58c2336c66d001655248c2885b0ee61be49bc466d8cda098c4c7486782ee41da35ec7072b1d1a164338c19069a2dda336c5ef2a96288a2e8c57118a9129e181810101ea45fc3b9444389ca3e3219ec0eb0679000616d8000880704ac201443b81ca0cf2201c1371f55049e09981271fa90cf622187a282ab453c7fd84f72289002e4aa815500162aa42ad86f30df229a4161807b00e61e4c2628475064215a451c4321a65646da131c94902ea05e4749415582aa2394aec81df9446426c0b88f8e838722a4377415592aa05541b941579dba1af20aac00b1552055c1bc80eb2382155c5398155035a1a0c3c9940b185d055e2fa800b1552121c1bc828101d647042ab8a730b16055414981ad04c61a14253938f0eb2174419e866d144105560758aa903be0a741ac8321041608140ab8155064622b40e1802b0876100a554c405081612fa539c4750b15296e0729408944330a466881ab0ad2262a35ed36b00190cf664786ef067a45f42c890fa8cdb19b435e49c19ce638e416e8e6090a72704429497f826e25fa500c1291f6d14a6294852d0a422d32294cb430a4e2cea0efc07d2855002e4aa81df0016216c46c858b2aca1a84510846f044e56d44e595d90c2214a450096930e75089e11483512aad002e4aa800b03bf12a42c5400b8016162a01ed3790df645fa005ca7308161a8425584af0ab65544053847709ae002c14b8227007a196c015837903be474c534400b8df21c0425784ab001601fc17d8a5a94e729cc2c5438d87da0f9c1c64a73895e502435089cb2bb203d41bc86cb2d01288625784ab1441296e1ac837294af19ec5544a278cd253fc23d4a21864a1d64500c6cd06f127f638393bc93ef196c13c49f39c1238142c88d9a937344244d1c17720e5262e7dc908b09ee425214ac2951946149c2908cc092fb156c205858a91cb239488e495592aa28824bbc4b9096601fa36fc07b28e907ee0fd86de92db03d4b404955931642642c7909291f718c44b648e5a236164483b47b7847e0a1456295790f6e2fe2454cacf197d21fe6639461197d20e632c865f0da90d0e35084a9068620fa41bca271dcd092e41b824b049e3b1241bcecb049a406a3f3c97d1ece093475044218752108420d8d168f77197432b8cb90d9d1ede1bf8b3c8627037c18943dd983e0f741e88f208edb3e5c764818f20051b9e1fb83f30da51b063608191031e3c52360cfe703263afa343cec1049a3f22261c3f707e61b5a0efc1df04f110be1f78b62856b0ea41ee83d11be5003e32e85b90cae16fc5ab85310da5000e217853d0006530433186f10a7e1ccc26187530c660ad4199850b0b06003c2458063003a3394a77400f8cba199437f86570aaa0cb41ae835f0daa003c3df42b5885e1ccc00186f109861d4c31981e50cba199432b853f0a7a161415a86d5001e09e48f0861586b20dda261c74f193910be26180030cba51f4217848b0b06018c579801c8987000c02a8585036e130c6548c15068e23b457044c3800614f42dd85bd00aa10bc92f8583029e54241e3850b0b76323c0db86ff0b720cbc17e82cf166a17c45a388e50ade22a44aa800c885f15d4001853d0de214fc39982fd0b061d4ca6086ff172e2cd426282cf16da25da1a1c26109090cf68a29457219d0b5e35089fc856b0dac1ae88810092011c4e24003800614fc29e836b06ba0ad414988d311f601244e242b580060dac1ae850b0b0604444e2422b8d021b520eec42f0da9000e2c28002838b016c4f9402d81b623ca00dc56f27aa02bc2e44003867208ac39986150a7a000c016801b038a2b245fc9549194a1c343db8ba4838b147c8b485830569006e001853d0e6618540169625000e0bf43a9861f0bf215d41158055065e0714aa4801b0b061c3c0ee870f0cf2324c3b285c919023374459821d2c41077655787b7171107163878733000e0bf43a980590a7e14f439e93ff0ac6295c7c79103115607f409782f722ba1f9c3f687bb0fb6498c5bd83bf16b6077414790cf0186234200dcbdf19263042001c22b0c2a14fc399853d0d024b64001800705fa1d4c31986270036490c25c800f123e234407f89e913ee27c419d856905ad006e39986150456000c00382fd0ea617e434092d90a7e14f4197801b0daa1a1c0e2833d15fe29ca19ec837098507165bd8b1310f62dca001c6150d0214fc399853d065e1c3c00382fd0ea618cc313856f038a1a8c92184b9001e247c46880ff04f2000c19d82190dce1b020e2c56f0c2a1ccc00382fd0ea6189c2fc870f0d024b64115853f0a7a0cbc00d86d50d0e0cf41a283430dce07149bd86c08dcf0a7ca2a46c1838a2aa4a50434396f62a7c5bb8b172d1e4f5219ec56f0d024b6428f93ff115622d48ae8783067a0cec41c8376867b48943b68b7b0dce1c9c5ad968d14d9006e31984b90d82247ca83801b0462471218dc67308c108ae19c8d0f0e66185402c853f0a7a0cbc00382fd0ea6189c19e857504562b446568c41196a02bc459881b24b2160c63b422b8e66001c17e87530c4e187c31985f9065e28041a1887f14b6249c351822b0cb61b1c13b827906be51144dc889884571a8cb0992430456478418d889886872f9c6498c20867b0cbc29f86150e66343c00382fd0ea6)))) (q (q (ReplayFast.packedGroup 6 0x572436a4dbf9a26162a690cd211b3605746c040918cd20eac0484dbb825204dc7db4d49a45a162a1cac395204d11ae350866908d61b523b6c76d1a923b6c0ca8faa9a93062c0c48eb0992352cc6484d2b8c961b424f0c0e92381219e131886680033a4c7fd914b228a034400041bd93c244f47498f2d228a0f440de4c4f86ee52744aa42758b0609d241bc8371a56313a4fdcdbb1b7e27ec7d6490d921a412259bd0c5166e3fa25c7d11d2236163c88b4b6796ce2e3c6a48f5e9a7315540ef444f9a720f0a218cb6b0862113a6e1d07f1f06056c81f4dc192aa1dca6dfc191031a3e626ddd0731fb206248164db3a38a15d26d8ce8b02ba410a6d7c11f154136b62aa8da7aa9e30a26d1cadd03022ac26d0c6d728661b526c8c3d107b637ba6c6c0e10ea251144794d8b956e1bbc39f8e95209a058c7c84c5b88ea316a6c2d5051095360e2aa8d749aff3c147ec8195205935eea2289509a1304ec684442b885638a40b58f449af31b7c8f04d778d02586a6bac05b1a2935c62a2800a8643039419087a296c74f445b14cb7ace24b0c65b4d098a3652ba500d24306b1222659983588efb34240af81711e85174626e8bcd0ba21df444447d78bd25492219c0730865049e2018127140241b23cac271000b21944dd828f0fba1f5c3ca80049adf03d4181405580aa00ea6b6c0e719d135ae44d8c549ac3038448d4d5f84de0d624a4c9491dcd356e8138f6f02ca43c26aac1f9040242c2642c2e32175226e44d8c852025226e0af889a9aa741c4815815d1ced35468818f7502fa39da6a7cf77205a059c8844c29985235440c0817f1c5d351e6a78d4702da05fc7a74d519cfa05f47bd4d4fa0623dec0b3911c8eb71d6c8384bb3a8522aa25c7cb8f02ca404a554c06b1766395c0bd8f5e936b26d45548e569a97445c7478169208d35260af8f4e9a8f3e3c82581652239350e5b5888a9a831654b4190489a7b3db4833817321d934ee0b38ec29a7315543824d33a48634ca69ac65b259534ce36a86d70d3a5a2a697d04902ba3a42696c0732a5d34ae0bb81731c1d34a64a183d902be05c47a44d1f83ee07f40f8909e99af07f468f49878b2a0f641e991328263261c0984af38cc62bca567ce7b19ae40ba286d00702ce3d5a282c50d0a09081e103817902e63cda103cf3d1fbd04c60988acf02563cca002c043008200147de8e311f8a081c7e04d1f83e23d92684cd092001250e4a1908f07b642024a1c3df07b2420a096c12d1286347a201c13508052fd624984fd89fa2fd268fd06d025f04bc0998f5a8a6f0f541ed9130893f0f7c24f92930a6d34760ff960e9a37010401f8eb29a2f53946c54d0982ca3d4267fccff02be05c47a54cffa01a05947ac4ce1a17e44241298f0c8a6f0f7c29b4acb81c62b2a66bc1631ef133367ba902b02c639da388c7290e2133268a78f8d1d2215540b190489983331c5c24a678a42299a65dd26b015d08d638d8707046932e634c8548996b22041b84c999cca41840bb90d2991b32347b9906f02de39d2646ce4b02e605dc7134c8191320c649674c618e4a318263fc67f0da931de3838ab298d70e2ca854453896a1a042294ab59c224f5c9e38ab492eb17e44ba4c618e361c9c5db4317862e44b262ad0771cfa05748184c53a9b60f0a614ce93223a05ec7c74c1f9d0a44b40be8f828e831c1c3a04bfb85fa13b25dec70f0e0e3002437c71b27b113f664c886f18ed0ffe6498c8c85c3132c1db8729116622c4938927b2bd6228c1ff82e10bf247dc27e4aa39546328243ac70f10e913d6387870d17f50b56afe82d509e9221644286b88d4f1a9cae84ba98df61d522a6d2ed0ebe19ec2e44449814e46dc21d843708921a04045844c87d305141f4442f885e05142a64317a0fe442c0b0817302ee40fc7c18e85057a0c5a5c8cd3f1b152d9e7bd907702b640c2511d30520cd0a360fe828c8ecf0cd4337876690cf39f4433911c9257117ca6948fd925623f4727815b1c55077e51181df22392d8e20294ec96c3038c6724a79910629e40ae8adc96b700fc0de46598cb2197c3674b47800e0b3437d8752968b1bcc37c8752968740b47bb81631cf12c361f98936935326a486e4aff814e2b2e2258b5c956f2b2c55b8adc95e7196432f84052bad2b56635852d18f92b3e4c381311eb52abe0f981fd216d2aa64da80c51dd1273e4e78f5694e723742ad4a6798ea149c6354a218aca21364268a2094cb01ec03984c4947330042938bf68cdb19b45324a21986a14b462549cf9d3606647a044a7894e403c83d81971f6d262e4c589cf1fca065478949cf832e066475e490d921a404a4c4c9892091263e10780128c5318ac314807e8917122c83d848b201e0664772498b9da640e40cd8fa29313446c0b28f8c9293064c0cc9010928f251c08a89e492430a5ca1b48ad8cb61984369484d8a4e148461f4811a0263ba40cc907e8cdb19b40c681891fc519b681b81911f41129e9ac89ce8917122c81c818b1e25122e0c681931da5002e005925f091619b4253954911ca3772253c3a9071e129c22a466d93e6002a06ac2fd1312304a005c00b01aa19b4a228a3881ab002c336897d09ae0484247400b8bea002c456866d0b16120422c94452aca248488c90751fbe445473d911107be035427b861d15a6213404e88109243162c2409445066e) (ReplayFast.packedGroup 6 0x437f86570cba0d7436886d515c61b8c03c8075295603c4a89940b0f7d03c62c3858b0002197432b835d0cca079436a847704f2334a000c0f106720d7c1b58369000209d406d944524724cf43a8884b19d237340f082f101b633a44258751267a48e40f182a304a20afc31e42f18b065572151c2a307d10afe9109443011e5972128d2a1017e0944910863c83c7036c674884b0ea24cf44938583099e55744ae83e9199a17ac6c541e183c2078c9ee82772485078e24192211b41078636b81e31a66249c2f581e10cfe25740e7895683c7472c52681e284eb000407880071a1203c41af8d750aaa23ca000c0f106d60d7c000927f04ea4cf42c393dd2cba1ab450d427581e20d7c13a8304852b1a7c6d04251956e0bc44b441c59ff23cac0cd912a800303c41b5835f06720cbc00083bd01b651142c582bf0ea233a423b81c50aba10241f48969063e09440ab86850d6a2b1c20082948813120c23b8d351b651006630854887d341247fc819722550ef6078835f00020c169f088f28547362c666400181e20da41b5835f0672553c2aa8cf70b160afc22c82752aca191c45d805b1aa2307c66490ed03fa000213ac0f106be33dc6c14231899e4614b2941bda882507ca1640918d3e1a040de91fb012106f623e86a108ee098436a40f181e2536c11881bd15cd08c613a81bd01e20b1c15b82bd04620ce41ae840929b62ce400385510e061ddc44494db2c4610bc550877706b209cc21b89bb04e2354c0998a2303fa001c20286690d06111443283050c06144c31a83e914f20a8a182c90d1aa604cc2c5873b08b212042ed83e90802017c3c788150ec22cfc1de815d060910de06f843e885f1ddc3b94409881206f407894db167110260de8ab8880301140208a07149616547f743e99286261c29b8db087031b0c8f54275837a03c42ba8274862f26741ef963e85470d64123879484eb109455c421f85b20b6c64241bd81e20ce445d82b7000e15542ab8703037a1ddca6d832f0fbe0c5a101d4db138906f60de800701e20adc19c85570e0603d40ac801729b629842aa8d6f11760af4101821f0c0614242c182a32b6e2554341863504e90a8e532940a843f03c419c88bb040606f400382b70aae1c0ca6d85551ade0af42c5842f0546087c1ae89c4843f269410f83768547115c200895522aa17a413a421f885e162c28794db01ea11d42f68683281657c413a85690545080e0de82311e12080c2c541bd867206f42c1800701e20adc2ab87030a12536c2aa88bb029e080c25f89550d0a1742101c339000e03c415b85570e06142407a85590aaa22ec15e8231065e080c1ae8c4f0d0a0c5a101c0070c0629841bb83590d4609e410181e6837b03c419c88bb037a536c2aa83812a12087a1c0c79328150a8e7499103229e0e048a94275847e43ec1c884dd131a05dc15141bd8b160ce407894db0ab2155445d8231037a527494b83e9043f255410f41bd8b160ce453080f101ea056400b823108120adc45d82c7057a162c00385570e061564af481bd252e1f5c36b41bdabd2357c1bb845929b615546b786c708de2654a058123043e15a41ac82470379087eaa484dc81e3113ca2280f104ea155410f835d2baa181c5658dc5003e1ab44468dc2843f09d422780f10462001c225875b086e1dd41bb82b1043d1d6e2ba82748a331a7c63f444b84ea155422780f1288a08c43bc8437014e02942c28073003e04745504275911603c422794450672001c18180fb281e1ddc4e240f1889e5114078835d2a5a32da078c44f288a0ce419780f106b60ac413a8555196d09d62258519062e222c34285ef2b7e09d44aa4519800e162c6df95bf23aa3702225d5b5111503c62279445106e2dac2aa89970aea112c22389170eb607f422794450a1e104c1188339065e03c428c877281e3162c2a290d501e21eda41bc88b067217bcadf8d2e85e34d0c00641dd8d020774334424f8d6628749679285106e093c42182f09abf19fc340941329721b5a6a0c025021934bea828dc095ab0a6c330865b110218a436783ed2ce5289e1ef853692ff34bc84c4381805e25fa118c33915aa511411894db1ade2a82118cad50cb61984ae480070702289c6e48ad504620e045138d5e870308c456a90d100e6001c6a083811abf51141e44d4195aa5114330843b21a2196cb0982311abe541422395c9132e0ce41ad89170eb6143c0fe877301e323c44868d411ebe59c44a180f12131372609e83769abf08c44454a278cc2196ca7f866706720d6c1aa8a271abd08c656a90d100ea198432d843b288a5724a7f83390aaa298411895051b82254e1aa89529b7712142c54ad58cce198432d8339089e536c56a896d1b7609841e44dbb889e2b5415e837692db198432d896c95ab2b5422782b70cc2196c19c80070eee57dc3818551157111ee23d8d5f949a08c256ac6670cc2196c6e482bd1abe2b54130837695ab357c56a8dbb1b910bc60fe828f25560bc26ddd4db0aaa0f226afcad51b920ce46af94db143d04ce0998dba9b9f007c09047db8fda1f6c1474dcd88ee0c4a6e4cad51b8f15541e14ad595720ce4330865b2602056407a870494cf299c56a4aaf87520e3cada95bf14bd25c655789709b8704641e44cb79b8620464088193031a3b5a28cc4f3154206ac1ce8519196d371634f86810876)) (q (ReplayFast.packedGroup 6 0x3c221bc44b06f20b0421b8b6b050d10de32b865d0da216e45af94bd19be2b8419b8436889700dc2dc85bb0c6a07841bc42ff88ee544a0dbc1b7089e052413f865d0cae0bfc373844b23c21b4a225c037267a192a17fc3e9006e16e42dd863508961bfc17f444f87d20bc2225c6ff05a10bc62aa82f087d309fc01b8000836f195c32e83e904fe195c01b865d0b7216ec31a86d515c6015c5b5933d036d105e37f82ce87d31b4420041b787d200dc2dd85b90c6a06dc32e86570daa2b8c10781ed12d61acc1d48035060a358c6e58ba3082d09fe2d0859f04fd100601b83a9071e321c1ded669072f00dc2dc85bb195e0e5a17fc3bd059909fe2d1827e85770da41b582fe84ff155415d827f080111164fa8ae6857709fc15d8a1102bf366c6f0815f1b010aee2aa82ba872f00dc2dc85bb19610aee178827f8aaa348401b865d0cca0aec15e82ff0e12038c5b68af100f601e43dd804f06ba09fa17fc0370cba16e432b85bb0daa18d46a642bb888a1bfc15d8b5706ce0b3a15dc413036e0bfc2c6803707520e3c32e85b90cae16ec36a863516be1bbca6282bb1a4e07d41cb8043147e2ff46dc4397806e16ec2dc865d0cae1b5431a8b5f072e0ea401a805f105a12946fe4445806e19742dc86570b7657549ed86d50aaa15dc31a8b5f0dde5314a4487be8883106c6fe443f89be381221dc4df10110f661ec83a8886f0ea46cf85c31bbd09b61d4838f0b7216ec64b826c885f284492f40038a76000a143c3a9071e16e414343f383e607c46de43e9810a361c0678d0687b3137c2728d44877b0ea41c786570b7e08341da4397810a364c06b8d86861f0ea42dc89af13ca0e5c50943059b220ea209ac1351aba365217fc3a907b20f6c6fb41b7a9ce369201bc1b707d200dc0a491e1006e06dc17f8d6d0cae197436a82fd060a0fa437b86ff0b7216ec37884370ea50bfe37f83e9060a0ea41c786570b7e0b34168874f05fe0ed2182c3e9006e06dc0018b0d0cba00dc32b836b0daa00dc1f481b70dee16e42dd86f1267a0da45808752806f0fa4182830f006e54242004037806e0c3c5b583bd2a5a0c3c60943bd9ae628c2187c3e9060a051401b83f3036e000c2a34305885e0ef45b580378dee1bc4992830f07d206dc1d4838f0cc6195c01b84510876000c2ba8305146d10ee1f4830f028a0fdc0db8546806f0fa40a283f70e9e06dc37b865d0dfe16e432b85bb0de207942a3803700061b5421bc2cb041e2c02187ca0907d252fc0db86fd061e142c001888f05e210dc2aa8a42886f0fa41fb86f70cba195c37894d327b600dc36a8b972812028c00f88f50f7d0c3e1f481b707520e3c32e85b90cae16ec3f28b010daa0c3c52f95b524bd0c3e37b865d2baa0c3c2c585550ef60d741784431841e0b2a217cc91155e497a09ac137026a3622204cd9d1b290ef62aa8a4485e32e4469f8d6902ca34da0dbc409036e0bc44c941b7836e155455741b785e20ef40db84098b3e0fa2200d4e51a2e341c0b48d6887d31bdc9bc41b7836e341c6cb816b1ad10ef6178855519220c1637b86f12a1257643aa42f18b4e4c4c37886f70eaa0da417886ff2b0616e42df853105a10bc633186fd1655050e35781428113003c00080070112536c09e86388113000400794db01122d9c115c0fb0605022604494db112d02262aa94db1395003e00780890d3e08ac07180a70d025722115c0890b0a0bc4044869f04560bc4044800f00021a7c053807700ea0dd46d08355014a008c010957f0b0e0f12178c089001e1a7c21d4231847e0a146ac41e580320792044c305001e000411882a706561984044843b0c0e34d2118c00f288a0c141e48231001e11042ba8681140108c600782f1060a08c218fc041007e346c4e8815f1d550c160078087060a502c03991b6860b155400081de85e300042c5892b1ae10b7e0008374849f093c45442bf8bba2852151c39f1471003e000800f1ad509d611f8a250bfa28a2127d19b134639e2007c55510ce00060078275028200040708b6c800300040078275058e093c2dc85bb0c6a0ea41c7836b050f325c5d185c884eb00042dc85bb049e18d4007933d07520e3c1b4898084a3478436a424f8002003c32e865706d648e499e8d2a83c3197432b81e10da1078e03480670c9506de6678d7d02ee3412096c5551a41003e000800f01e3366cb3481ab173d003e00082510dfe078c0db80f1001e04b20dbc6ff16ae04b6a6d82ce81e306dc0f1850b00021bdc07892c504ea094419c812d0862536c522412d8cca0b7c2aa8925134a536c096824f1919078e00086f704ea06dc128865d0dfa1bfc32b81e3001e0b3c15186cf19aa0a1c28e42a38dee197437e86570da60a1c28e81452ae5078e07880010dee4b1413a81b707520e3c3318cf507e60a8c2aa95bf03c60a6ca7742a387e610c4a6f8a4484eb160c0dbc0010dee03c496281b70b150796032810c836f000412881e5036d09466558cbd19390796a5583a9071e1bfc32b85bf059e2cd4a7d83b4836f000437b80f1258a06dc19c865d0dfe195c0f1836716ae0a5c18782cf2ca207943678cd5297a1a146f341e595e22d4c35f847717a20ad44ca94c50f72294a0f1c00101e2197432b86d106ee078665e86d481e3000437f86570cba0d7436886d515c61b8c1fa807901e2536c2a78cf481e3) (q (ReplayFast.packedGroup 6 0x7ec550899d04ea0c5c4e9963f18aa0cec36b82b706b60b1c2fc87031aa6100c4f38719129a09b419d82d5000a22ac8c780d485e300249ed95d505c337241e441fba9b627ec1e482bd11c60ddc14b80be81ab03540fd81510622460453f41e180120ce43a48611054e50f439d832b28e6078216ac0af05aa172433e8c5c85ab1d94057870719e509862fa89c483c31fcc69a83610595006e2bb801a822707841e4401b803600e206acc5d17ce310418d8b2c803715742aa85790aa60b5410b8113000e136c9bc82fd01aa1bec38c8759065e0bc4182826106760d64921866b05c2006c455915d244a1cac61841138cf2001c26d821726f20bf437d87190eb20bc42fc826106762614609832f154202a408982e10036324c45585c922ba23b49128b7a85c30b84455915d244a1cac63842e18eca02bc37084f52d0a31ba089c7590bf207ec0a882e10036044c1ff42e199462b444e68bac84c300241bb83c90d861b2413042d58aaa0b52089c8b310c61d642fc8113179633441708cee85ab085c16a4305986631346318b9318ba310444892b9015d0bc6004800729b659f4a44812100f2298a16ac009067222e4a1e87f2857f1c1c55988b110c21a2430082d50bc10ad634585d313c5070e18c89c480730ad401c82870af618140e142878aba18143b486ef26aa0a1a01cc1f500720aeea6d85550af209d457442b58072014a143c71b001a055c43f93a117c509fe3b48cfc84eb1114550403983ea00e412885790af615442aa855d084a002400394db12fe35ac15e82c7056e100c6a9870304ea2a844ce831715ce0d74511894d06b200161238271000a13f42468c6884eb1c6444d8ae7067609b63b788bd0f022ad201cc1f50aaa00e42128d6a8073536c2bb85550af615e412880070e7a0af416387550e6200e4a11842515ce25fc5138d5302660d641ae82471376288c550894d051a09c452c89eb145d09462aa8425067235aa0f1c1e3078507d60fa8dc684631bd45d441f58aee07d20fdcc211926300a0fac55503c74f6c55081e1823e57ec09041b7867620420afc6bb0d1904d6aa685c6825f16a462d412d8ade1d9a01ac129006903c609b812e806700cc0fd409b8e520f0204bc6f3012d021606587d880af0f544044037985e29a201ac1f3137d0026096803500b6002201ac035001203c41d4838f14be16c425a81e0806b04b400483a90cba195c01b85b1006a1b3c220815e806f03c4004866324be5554a8f85a9057630a201ac0370b7616e431a80090b620fdc3dd4009806e0ea41c785b90b7616fc01a8067009601340f1800919e2366451d81cf1781002601a81e5006a0194034800901e200dc2a7827f07b210242c889e8806b00d407883a9071e297c22a80e5013500d6004812d006a00dc2dc85bb0462159c02b4035825a00d400480370a8a54149a880851b3204d46fd8583291d04d601b83a90836164c2e54085806e305a02bc56304a100d60788009006e16ec2dc803513e608c201ac03501e2238201ac0f1001200dc1d4838f0b7216ec2de8635006a104c52f84b312f62d4c65e896b078e27cc09a83f3047e0a146538c6d1bea0df427883b7010a3a8c6ca403581e200244f995490259002602b826d0b4a00dc0f1804d0092163464a827f001212d413a830f19f215ac00c8017006e16e44848a030bfa27c2004c27f006e078c026804b00920ea437b865d036e07d400483971b1e137c6da86dc80130ad400483a9006a38046b2843b1be509fe64a803703c60134025804901e216ec7038db71be2349415f426d80ae03c41d4838f14be04b4136827f29a6108213fc0370b7216ec4de89b70bfa26ca13ac04d009200dc0f18c95061e33e402585bb137a26dc12885231b6909b6023804d127a03c41d4838f14be00dc0f18dfb1a62106c6ab89a682bf00dc136966880af057c2d2805684db00dc2dd85b90c16316444f8c5e82bf015c07883a9071e297c01b925f0aee291ca84815e84a300dc2dc85bb299907861d4812d087e00dc1de412d81e2382202bc0f10b66015c09681e1097600dc1d4838f0dfe16e432b85bb0b7e497caec940b00f20b2c31d83b483c303c42d984b5097a03c492f815fa8123242096c40103c203c412895d924bd015e07885b300ae0c1401b85b90b7604b415e94db2992078412886b30976497ca058079058e18ec0af425181e200dc2dc85bb0c6a3824a6287fe83c303c433185b90cae16f421784b0825b03c42d98401096a04b4aea8c90825b100401b865d0cae1b440f08ae3041e105a078c0f100ca04b40318bef01e2325401b81e3009a012c02485bb1c0a359c67689791be904b6078801704a25364096425184a200dc0788069000209b4a6f82f084db00dc0f1804d009216e42dd8c95297a283413a8cf884a3168401b80f103c6167c03487bb036e2d7c026804b16ae09b20dbcc95006e078c02680490b7216ec50c8a4114a2227c67c415fa98a04d41d48035071e366c6e98e0d192e02146aa93f481e303c40af827f06da0fa437f8d6d0599057e1f4855502bd03c60db80f1028209fc8f08251036e03c413f8037050e48e4a6f42878cae1974368803716be1bbca6282c10bf60a1a1f9c3f31b5207f46d54251836e03c413f8037028219742dc86570b76094431a40f187d206dc13f80370cba195c21b8bd70daa) (ReplayFast.packedGroup 6 0xf345d28339054e001c460927113d2236418f82070e66180c11f9689194d081e0608bf904862cf419c89e910b6053c5d286990ed2326c09a9177022a0694103950900150ad615a8243167a0d3c34c957915920d0c19b82ec86872b241198c6d174a090c59e821b115e5a5c26942ed847e1c6c68c423389520e143408405292a0d0c119858322a90ad61218b3d069e1a64abc8c3705da0ad43508ac90436552419b858319360a944fe88c1117a08fc3e287812bc602bc140950d19490ad66548243167a0d3caa482b5061b0cdc56442ed84862cf41a7876901822fe4abc8007054e55244fe823f085a162a121c0c126be2fe2060c24319522e940608cad0d16175456440c1818208fc1218ca915920bb459e916b234a1cd465386010b0e326c5d28c6d114621ac8b8935c85db0bb42c28c9a85db2e94564821d0b0e0bb463640c1974a0cfc150824319524e0c8d6803b0b122cf463682210d1e02c419a830d0fee479c0608ac8860f00ec9c14243860e32b42c28243193604d41838cad174a0454396833f0542090c2ca9579066a0544ab484631f321fd493981a50fc222dc173876505d605dc1bc952d1c69090e1838cad0b2a55e41978ba515920a8410e833f02a210a4a8087f70fea016c3e287e10b0a326c396811524ba118c173817705d6090c3498b3d049a1f3a2cac9e90e0e1c3411f891d19490c1e3b483070ee6001c2ca8ca70c3e1cc499245958d2216842ca8ac88b430bf400387330ea61d543198627000601640094595a4f2326a269c745194d0bb605882ec88c70cfc08a819d0f5a45c49ae8ac8885b1ccc1ec43cda46a31b42c1881719350f06455915d116649c411f828513d231b45d29231158a0f0464d8001000e0a9c66288d92376329a1e0c23f050a0d4c4f4873709a5089e1138c4d077f15ec21642ef800a16ca113cb87044e2f7419a83bf0e1e30d2113c3cd1892089c1408297164a10b45c38aad04360bbc2bc8c2c85df0d348f29384844f2ab41e68c49170e10b4113935f164a1a6410d82ef090e12b43638c2d270a22bc058969711820744623882327d228ca177d35f164a1a641e68c49044e19fc622870d155a19ec5c3834d0e4e1b5c2fc82ef189621bc90d832f054e1832177c5f9079a31245c3834d0c3e4dc46234227955a0f346248463164a089c92182ef0781118e5c3842d079a312496d8c2d270a23048f388630d2e19ec1a6846304365a5c2fc88af26b6311c0e8901927fa312c6229483046e5682231c42d25b630b49c288c1104602c434b86d70da2121c34e8463188e194497b43cd970e0d341e68c348b2305e4976442d955a310c2b48591067210b22c8cc430ad21644216cbdd22d231345c395010e0e1c346258c45085a4e0a2c8c9af11b24d7c5928337188615a418f87190b2232e46264591a6be2c941a98b8729520d245928b8724fe252c623442d935e247401d8c48882b500c20a842c8ac7498c647455390e6513c3c2819504b5153e110872903ae191229bc53d000614fc65a451d822a3fe42e085870bea046c84c90490a27062c7954505a396192227ec36d138913d633d875e89e3001c39982fd26f21d4c29f891e89cb1c1ca4544df9a6a09e2259c37307ca0de2258c6d72a420de213fc27f094b2174429448d8b3e00120d6c1ad0da907a60f4934e88fb2f6c5f2852317b911b65d98b66800b1684002446b8e1e1c346594455a3c609cc1ff444f8e66001c3aa82b107b1112e681837888930ce41ba4009801250d21c0c0090701077600481dc888b00246a4409180120242220c00912d9003e004800e81130024044443f801211aa18ec009063910ee0048504886f002457f44338012112215cc009057110be0048b32867b002419e434380120d0a210c0092d0106b600481ac883700245ae4417801257da204c0091205100e0048944880300243f843ff8012177a09ec00902790eae00483aa87fb0024b5a431380120c4a1f9c0091a190f8600483e080b3002402c43e9801257221ecc00928a90f06004923c877b0024b1e43b5801220121d4c00921a90e5e00491c4870b0024784431f8012184218dc00929fd0c5e004846c861f0024a0742c380120b0a182c009282d0bc6004949c85c30024a2342d580121e7215dc00928910a1e0048e5a81ef002407b40a180120282136c00923a9095e00485ec84a3002433441fb80121c0a0fac2f905f623da002c5730009078e3e983fc83c31554809411383ae3402060c28304ad02ee19f96a2800b15ec00240a78242047c00f8073017502969ed8112804f0cd419b8aa6800b009c002855503c215e406083c3014a029c011964883c30a5c92186d70cfe51ba060d4db04ea1b5c1f883a300460302098c00905c1026e19a87bd0db61b848ba407babd2502c03d83a2804f026c00285550aee04c40f18577071e157401386ef26aa0a1c65f8c67184e336433c83351fd61c2a013d4db0af2155401382ba826300140fa85790aaa536c029802787e20e8c01180270866043206ac3390c71026e2bb855504a2078a002c57b000900e6375809a80370e1446040058aee006c01c855d0aaa15442bc86b3000a0cbc0f0800711364f6c21280a52baa0bc44cb8cff00421df46948359026a091c921813113320c7c33f803102e205943f987dd03ee3ffa002c00903c2001c0f194db084a))))) (q (q (q (ReplayFast.packedGroup 6 0x579a0e0c73503810f0600388ef03f50e9e34f839687131a641524197aa6a065a1c3c5a309190e1657e9052870341fc55f903e86fb036c67443438006113a18ec31d0841013e027851126890b5e2c2803a858315bc06042bfa35a0a1214ad1ad09220a5cb1380890e6a0be417d923923c20a5215cc229085d08f619c82a7161505c6119858a82330bf406a8d6d06e103fe09d94db02320aac1664035847a3c3c01a8ee902e207947544035806a3c0c0258ef300923b041b6836301e63c5c07f89d918c908f601a8f0306d23ba411e80351e0601247608019057a3aa40c8815b1e2e21a476b423d847a00d4781804905720d6c4e242b9847a3ba470e81751e1d08f670e80351e06012c15c8ea905820af47768f0f047a0db41b180f301fe276446a42b9806a3c0c1b4817b1e1d00d60f28ea900923b0401a804b01ba26440948ef303e6258a01ac0491d82013479184f71e5613cc0258ef305720afc3f680350e7a293a15fc04d1e463c9c1e9804b009203744638ec109ee3cac77981f30252143c250924f1dd2169c4a78495093a12644a0895f05ae24ea15cc0491d82013479184f71e5613cc03280690b4a151a0cbc3df026e1e42087d4451ad503ce15f906701e63f4c087834313b640940cb90dd01b60d7c67482b921b10d0e15f90670aaa43b4087805a861b0084a8b4305800e04f2176c5e708fe508a15bc2b703f50b8623b831281e704ec08781b501e60d7c86e8aef204a036c0cc8efc81e74364577902501e60ae60b28f6c81e703cca1d410f821e3f4c15c82e121da059c812830505d90b8617090eb0b5a0bb2170c51f0b460012087c2ed0b4616a418290ed0b4e43ac1868f6d0686043c87190e9204a0b841be8227070210d4aaa437d8826107c60d8e6c821f43a40959025021e3a941be89db21ce54e41c04343a04a0d0c1c0c16b1cd90d0e27b90e7021e54e44ed430d860a40940b390ec860b560c7b685a321da05f4aa78e6c85db0afc83342e185c20afc8339583021e276c2be8b692cb90b86a6d8fd2857f069417089d313aa51147368177057d0b860d294db1a7a155448b42bf8aaa43b215cd4db1ed909d6243918884171a3c30088852d11072e0d981b100fd044636685b281ef15ac90f40e38ae61a0425a80e30c4a04442d980e101ee06c447d40e3822203dc31384b50d0214ec2a184050c4a15cc1c388fb2946156c15d80e3126612c20d7c0491541044e397807d2589044607b86270ae6175a07bc0f70d7629dc25a86590ae6114c032806700d22d8207bca77096a19642b984530b66150c2a080f700ce2d8207bca77096a15cc2d985410cb2114c340844d01c6224c1059567074e008c30340dd9de60b74760407d802a0d841ae835506ca0cd42c280dd01ee053c259807c81ef161c13a40dd8b0a048408f801f00e602e483b95ab00fb40c42fa84cc809f0b8447a401582260d841ae835506a60d9419d80150af62be4140804f05360a64540821b0cf603742ae807d16fe1c1c3ae88b323ce4d6c2c38b7080fb2474397807c81bb15ec5408b7702220cdc88e404f96ee2be41408b7d0d1e013c5bf80f701ba04462b08b7281bb1e9c88185f90c021cfc5bd914f01ba469a07bc70715f21a3c140855d0f4e18045bd86a50e6a06bc540404f96fa013c2ae8b7d16ee2be42c3811116e202c424986ed1e4e16145508a65023d013e5bb85850b0e00ec3ac89ef12a900562bd804f06c21cbc0038753270603dc1aa888d0bf20d741a9836505020cec15c82cd002a0a7c2768b7b039600ec58d8aeb1815072e2c481cb25f22c5c58d8b130e1e1a242b0920c839721ac43987810f0a072c58b8b1b14922c4a0e5c1d703950ae6397830483971a544538243043602c454c40f7809e1cbc089836106ba0a6c14c891d00fb001c9c180130ea6051448f404f86c20d741aa835306ca013c03e8b7b039616142c380f6856b536c55041cb957a161401281210b0e298413a40f78e6a1a7caf385e3071218841e2882b070101f62bd85db23660d741aa835300fa2c74b0f8aa680fb16142ed91b306c20d741aa835306ca01f40eb869520be42ec07b821b04861f348fe92f90e7e43349a28d011f920f9415a40f7953a045409a8fc880fb2c5c58a85270a8a1472027c58506a60d941aa835d06c2013c8d9807d0af6074c446811f01ee0f9406c8d6a81ef2dec0e580eb01ed072e6808b3f179a075c58e8b1716362c542c982be81ef2dec07b857f0b0216941e581cb16f62c745d08bf303ae02c477741cb8722263439f917c81ef47041c88d01131a17743b0404f86ca0d541ae8361009d0376283803a809f03dc16494db0e6a0814af386a50426037402784cd0722340459f82dd02ea38f207bc2052bce1cd435285e307d655ac10980dd039617340278aa9000e1cd415c80f729b6566c2048aa0840b08142824285847e0a1406040dd8222037405c84810042529a15ac189203d044e1aa835306ca0124023804b13ba0ad45bd890b022624d215ac33500920d941ae80470999090e1b9837906764b8a103c2e1024103065648337040e32b40608bf904d608fc3838243195214ac2c383c0848703045fc8ba5040e32b4135833906a61d2446285550112326c9ab805b2d55081e1218b3d069e55e41e688bd0f02081c2ae830d0ec5081e0608bf9056a32a41218b3d069e) (ReplayFast.packedGroup 6 0x116c620833b061630ec0548c2b08322c8c43788c124e2208c8f38c3d023211942bb822688cb02c434a83b71146119423385f9090e19449b086d68153040461f845b18821064591833b10de230408c830b187630f42568aab01522e1222dc57b0231106608c842d170a040461f8cc726be2f6a080cc3d02320c2c61d83cd091a10645ed833318822e14348919f118249c422d8b2306a2057c080445b987a15dc61a830b18764be422d85f9185612b4244441982321064216c57b188110665c2830b18760d1c9128243917a45c4ab441198832124408c835116462aac61e8b85066631041858c3b10f617e40eb93b51182479c3489697043630ac0038339054e0bf4054842d0eb2090c255893682330ce417e811906e512465ed8491000e30f420c80c10aea0cd40d5958922d2426c88e8c410f5e20c2248c0c10b0a45a46204419861630ec61f84910b0a310493188bd0f021c1c20c4491818230fc61e8c350a8a21342488c41170a125608a85c11ff24264090811f291217d400f80730d26412405c851289231c1c1858c3b24c622f43c08419976a2aaa185cc3d061630fc2488bdb0832330462044198b0a1062248c4190e72001c15383d8883310646208c35061630fc5c28cc717b60ce4248867b155512466638bdb069a1c7c38386bd273e1574026814f02f2556a20ccc3506161cd42bd80c10a8a2134248851d17090c2e1858c410af613e4398861f000e136c3a985070fca465418087c886170c2c5ed9019083208f2244c3cd0dae16cc14d829900c912161a8829702be1b5a185caab09f2546c10b8c390e1a24fc5c2425b9a6a0bd456f42558ad20c2a054d27123ce1a84391869104360d2c0eb87c725f2096c12a83ad0bf202a414084890da511fe330865b01be0a1a13bc29b0499040614b92430dae193413b407d80fa1b52007c00f02010f0600783c08397003c0e5446d801e14da231c00f09e107d600781f488bf003c56a42f5801e0bd222ec00f0c51114e0078a72889f003c956400b801e002a20fc00f12ed0ff60078a5482bf003c0af43cd801e1aea04bc00f012d024e0078092874b003c3f44325801e54c216fc00f09cd0ab60078922849b003c48f41c3801e1b620d7c00f1239055600789128157003c47b40a3801e53e2042c00f11d501fe00788dc80db003c46c4069801e1342033c00f11a50196007889280c7003c4434057801e2202026c00f10b5012e00788508057003c0154049801e01fa023c00f064900d69748000803b124c40740198cce121200bc46d03bd003e00b8019015601940318035036a003c023804900ce0a7400e83c90aae0c7c39782de803b006400b877700ae155c18f401980ca018c01a81b5008e012400e804d002e00d400780630096011c0338069098a11d419e801925520a72026c06500c6019c0348ce50099007650f801c809b005c0328063006a06d4224801980ae00d4031801700ca06d42aa831910cd005e0328063006a06d400c8017008e0124026405780ca018c01a81b5035d00d602b8019002e011c0248035009b05645504035806a167c02b804700920134550950903bd013602b80470092070c042403580da015c0268019002e011c0248aa124c200d44e281590aaa063c18c84dd02f23f82036c057008e0124550805700da113a042c057035d01b62bb856f13c9015e2d485a30b4e15dc2bc805702aa15bc4e38947083d015e4f289c9009a011c2b7914b055a4512007c3fd0146013402580470092003c1b183650b4e168c2d4803501e625c406480572296453c86791451ff6440c22e891080af003c051836500960d8c4b880f3008e01341fe85a910724a5c1d285a70b1a15bc48a8047006a0324026804b009202c4343824d1196432402b90cc801f01b41fe80a30b52168c2d3800f069e0ff42c6804d008e012401a8d152256449c7f491230ade15c4042406d8146003c22983cd034a011c024891911e6053caad8904801f003c05183cd12620ff402580470b46117c036836b19c20cdc480445f801e15bc50544538aee0ff62e280a287d7016416640a3835e15541fe84530af215bc05189c683df1cec18f40a3835e114c2ab85790aee117c05184b507d5028e2b88019035e005c0ac80a3044e269c39286970ed622f43c081ef08c60c7a0f7c571014606bc0a781ef127626cc2c8917688c7003c39d445f8ae215bc22980e31359114e22982c18ad20b02229c1af089f15541fec04700921372051c1af001e018c00b844f146a15a41fe80a3138606ac2aa8e55013a24021fec00f08be277c2278a350ad206bc00c8017008e056420281ab07fa24c405885551dcd113e032806300ce01a42278681096a15cc672961a889f003c02381af138615c4024844f0aaa22a2227c00f035e006400b8159138615c402380490632240419b85552b9d07966448cd2801f01940318047009215ec0da8aa10af601240328063036a003c9748019002e056418c8555236e07944e544358d3e09421abc7692d42158a055c357015507be026804b03dd0ef62b0914082ab0134024815483df186c51940ab815607bc1de44298926453220fc047006a013402496a91fe5102635184de87d7011c02692c3006a01245e6818f08ba3fca1f2c70f09910f3602580472ce90ab622e8034835f011c0d7410182020ab40ac43cb8c36)) (q (ReplayFast.packedGroup 6 0x536c05ecd3916cd017e09584f7221e447c1eb802f0082063c86c819304f6145c40087fd10160eec20685db0bba182422c90c1017a017a0c9c041223e443c27b812b031e436428f83d7005e064c40588470a6a59543098789019a0db483b4193831e43641eb802f077610342ed85dd0bfa17fc22c90c1279602f605e80c51e1d063e1eb802f019e07fc3c587892796200c405827b0bfa0eea063c0c7288a3c3a025c04b2c19062e87981f30402430449c911e82f30aac16541758b9a14c20aec2f92b4e0b2a0adc1bb0a6104ee10785cf246e5042090c7710a8d035e1c18471287254ac2f581bf08d20942061c5ad1095028e2ad865f081656542c54099814641fc01f94db01460264061818f01ae1554090944523360ce473c41218d8205e419c8f0481af03d46b78159011a3862061ce37288a15546b784eb0d81026601f94db0146030c020855520fe02640178177115255948929509057a43d40d4873d22520f7c1638a2f03f242a204cc099233626e2061cfaf02ee02962aa8fe68147560c01fc2850e7a035c01f80a31f36010405285fb19d235b472180c301d2036c810802f00de04ec4c5812b07be0484279954103fa0bf48134121850a00fc05280d7014604ec9c18ce901b603a4037898b07be3e6c0958ecb0bf6390c6b6902101861cf42c58459024240d40ad87312386406c12581f116b5056e38a82d4827748e41f0412187a6390c01780410256187427b88472a82347424f880b03ee40f42098907077240541bd94fc814b035c0518f9b007e48e499e82850e7a3d1c052944501c2358419290271316056c5798121206a187427b884f175e1fbc16e8671203640548e581b90642554ca88412181c251140ad9239267a0c946b08af30eb209f417684370ab5029606b80a31f363d1c0928031008200fc91c82850e7a390c0bd817d205a40ec1b4836b204e40840fe80cf014a036c42590390eb2048481a813b20360b748ef83df07b640dc819843908e504eea9585eb005212041e34121824a00c402083d519f5029647980a3807e48e499e94db27c204ec0da80a3032500fe06b82850e7a401c0d481a702ba536c7a388fd069600c4a228ecb007e056c1ce80a52912047c090848b088e01e40398025003e40cc21b860709c60f6c358902119ae4a520aed00703521cf41e48f9b288a390c47e802f02ea40b415e8395031605741e782e107c219b41ef84a6831707e4163901482bb010451740d781ae062c47e94db20fe06240ae8e3681af062c14280d729b64f8409d81b50327036c21d40d7a4721cf447980db19d206d448d884b02460b84263818d008206647158e711d0200c40b283df16860dac73381fd01ae064c4874199808200bc0b4816301a22d0c7bf8f6f06d60f7c7b490ab03fa064e08a9540831b3ce40b18e3683173634a22818b0792056c08f8d2d0241062ea6d85fb0791056e1ec83c90a16122c21d815b031606340c98e9902e63b54060857509c6111c766418b8792142c24589cf0182138c27089490aea111c80481991dc1056e1ec907f08b6056c0c58ea088b70f641a5843b0792142c2458f47018215d42718447206510ee1ec83c2885b10b41a6834916b110b6581834f17850f661ec851b11e50f6600383d905564cbc47944278e66001c17e846d0ea900e63f18115076e00e21dfce3d1c3a063c72b438f89ae00aa159c5af0009092629480b114cd076e3838527263d01462fc861f13062dea00ac24903b62c5c2b48051002a2c2458a424983b62c5c2b480510e0e21543c083be83b701443838015162a076c58d857b163e15e458885f3117e22f441a878105662c3c33b838f162615bc38541db962619bc0288707002a2c5438f84cb0a4615bc44e875d09ca2dec45888ab0bf249ec8ae82492d422c7a00ac0150aee2c5a00ac0150b0a2c7a00ac1db117a1e0400a8b12877f4e4453741db80a2217c2c18b1080a32c741df8b13084e2c6c2bb80e3079a2c542468b0f099615ac21684ad00a20bbc24481db163110b65898427163615dc58a84cb00222c7c4738af900e20d6428f8418884f004458f945d115645749188af888330f340af82ee877f2c7458b8af91626004458f93b5117a1e0400ad4530cf629ba008c3bf163606bc58c84190ef215ec58b85871622161400a8b1315f22c542af934b161e2104008964524e225d21dfc5850af62c5c2c383bf162110662c38b110af62c5c9748b1b0b0a0efe58a89d716250e6e52485610c1d070e23680030a7a14fc3a78047294a070a1a5c92924ae143208cc30f060504060808c4102320c2e2c283be823302a41a580c102023104279803b02322e149c1830a86970404216411b9e4e4f7408d914713390c2e426851c82330c2c08c8c34861704048b58c40823304640808587188104660808c410232086e2bd80c0823302a46158101188246b461f870709e6163442695892d3d04060808b2301521a2c9af8bdb155617545c241018202086c61f80a90cde04642fc824706160e6c5ed430b800e1cc417e8757054e08f418f91cb0d4e176421d8c6a843702a43838aab170a0d2c19b9368823302a45c2922f118221e42138aaa820330ec054868b1556086c1418b8503ae0d2c8fa922e81530c2c61d8101187e1064591845b188202a41a78b85198e075c5ed90c52bba1e32054c101187e) (q (ReplayFast.packedGroup 6 0x1b5425c96450c62011c20d89a525b25a2c41f83330b0a508c50281af072e056c319841f02461acc39e9383268e4d143a689ff082e24bc3b68d1f010a11ec17b80230fda032c70f924f13f20f441c28afd04723942042d3a30521019608980e7010a017414d829905fa01942ba40e785fa039c02e829b053201940b84067828e019a095c6a5038104961b084fc823b0d242a740df81be0bfa08bc05f14d5044606d8b2e820b16ac15940fd86e201741b940cb96c635da042c08505360a64082805d05fa019407380fd028a186406540fd85320bf404280a38026189c5a34085820a0bf40738299010a028c09f8057023a0fbc01280fd042e26aa051c1110d4201741ae89c506ba0a6c14c805d05fa0194073829725420ed436480a282230a6c14c805d05fa0194073858a810b041414c82fd028a09dc0428b450cb254242ad410580ba0a6c14c82fd00ca039c14b800b0eb20d7436186cd0d922554082834507d20264967410580ba0bf43ac86cd12aa1b24361829b05320194073800b06ba0a5c1f4842d01323202032c065000a04443ac40f98aea002a073c29b08c502b6340844c80cf0524611405d86d6017405680ef06da039c0338ce906d618e2077c335066e2a02068ca7d0be102b603380e719d202b2065c2170195028e5a280a2810b02141d287588193087c59b40ad86d60db41b28105015a034402e8b3704ba0ca4aa780c881a32bbc07740ad815a0a5c082806706d6039c1b281b5247203e4068873d2be2074c354805d08020322068c11701a103e60738067109604141b683650eb203e4068c02701a102b6082836d06ca43dc082836b06da0d9410280ff0159045e1b5836d168e0b7c01e410586d6039c1b68365022e0494082801702562bbc997801f01fa02e419390bb20563c0c1848253002904ae1b2836d06d6045c0928105190a3f5a082c967235e52a493f81050949049608b836b06da03fc7eb82e3217609940cd8f02822f034408b836d06d603fc16d81252a9e05ec71e412586da0dac09280ff05b60db41b282d904ca23ca092c36d01aa0cfc1a48014822f045c03380e70ea1045e1b28f831e7e0db41344109a1a210ca056c0ad1fd103e687b912b0e7e44ba077c327055e4cba06bc42b159d0326742817b1f05019e1b280c906d60db407f80670362039c06b810d003e02e447940d781920dac1c38d4681930dac1c381b1281654b461440ad85ba4312033c36b002e06c4033829306da0dac065838706ca0a5c14095af019215ec003833709461a2c1e783350cde236c46f8a9b0e1e15bc906875d0992440c2fc88b30b4e15dc2bc820107421d64411914f08fa1fec056843c81a30dac00b40cb80260434012958502f1032619a83371549031e39682e880bf511402f40c588f20ffc23f831680bf2e7402f8ab8813f1ccc001875480d70fdc468405f81b633a42bc89652aa9005e00b805d018e41da02ec01700ba3c3c06580c50192445c73e90d90b52017c1909239025d017e362833c80bb511400b8e7d01a2445c020c4770b5248e418940178312017400b8b8f00be3c3c0958fe1032a063a00bc05f0256133402e858d022e027c035911307ce062488d812b1fc203e47bd80ef024a03a42608413002e13cc292877f078a443c1bd83990ffa1e7c084401780ba1634035911313c203a404f812b1fc203e47bd80ef024a010400b81f3123643cc0fe820121b21b3488f406b822e017c02e858d0312446c0958fe101f23dec077812500820f5404f81f301ae03a4035910f1af2104c0de409f8312446c07c8f7b013e138488e84390ae9045e02f8f0f0312446c0958fe101f23dec0ca9031022e13840dc411780be04ac0c4911b1fc211bc88984f708b203e47bd8117099a03a40778125008207cc035910f081a20343cd8108822f062488d83d508de444a035c3ed02c5017e02e8189022e444c02f8b8f0aaa40c4a22806b1cf9058e0f6818b028e012202fc189223604ac7f0858d01f211dc37482e11cfa0fb41fa809f00bd045e02e818902563f840c99077263255940d4406b81f2058c7bd405d8312446c07c812b1fc2017427b9113022e01ac0c9c0f91ef654e43238192822f04ac06b8f0f1fc203e40ca8dad2061035e09584cc80bb04ac7f0805d01ae3c3c266819b037d035e07c81f1288a036c61485a31235017600b8189223604ac7f080f91ef60494018804100ba0b4caa084e1073e0e1c88e405d8312446c0958fe101f23dec092818b221e027c29988490f36510200bc189223604ac7f080f91ef603bc092805d07be0f6c1f183d5222e443c88f9113002e0bd487980d7022e1e943d087ef0f36344429782f281af04ac7f082dd01ae43020dfc363221506260c485a7037d01aea22806a83e700c46f141bf825606fc26681f181f2511455441bf82563f8442580db1e1e016c0ca818f223906e62aa911c81f306240958fe1037240c407c80db032a3c3a07cc0f9165e062207cc0f91cfa44740dc816b206103e60dc81890bf6306ca1d80f9169106ee2d791e0833305042d681988373560c0c4c189025615544339445099906268189077025606247f041a9831240c20ccc12100b103360ae8048818f03340638e7c83272d3c818412b83262bbc09541938256536c7bd90311a8e2d3c0708746831743cc0fc818b214d063e2aa90308257) (ReplayFast.packedGroup 6 0x196c09c8199035203340748363009210c456f40cd854e04e4066815d0155033633081390cb606640d481af00ea03320d7c6610cb606a41918667083e0124257825e83530fd436840cd854e04e406641998272066405591e106e9066609c807506de06d40fa80fc831f033c147413985f603f40c7822908fe0c8c17d80d502720504550418f854e0cac17d80d50282112c2ac82f081f312a425680f8831b06341808639028200a20c6c2fd031a052c1268758831b03a4014414b854e06348bf82a7031a0b340a582d1041a0ab20c6c145031a063c1564193842a10c20c7c2a725a605720c6d2d30051062e10884ee821f043c5504189836e0e020c3d4db111505ee45888bf04b1011e023875882d705ac0b38e2e829b19544fb40fb8b52478202bc24b204100de032805d02f603ec04485a5006e05141f9940b029a015a01bc03702f60174382414d87ee19642ad403785364344aea91b7080e1a0421a803706ba54b40bd805d01f605341a5829708a609fa0a6c14516d900de07d817b0532017401b814500ae0e941f783f70cb2053405695d4829b03ec02e817b006e542451e40fb82f60a6414d806500ba02242d986cb096a12ec3d186c5015603ec227810b030e0a6402e8065011205ec2d980ab0d9612d43d186c501f6042c19c8421157103ee02e803711320d9c0a680fb0ab20c720c3c37304ae28f20bdc05d00ca058a0b8c92d0841058e1c3808882bf01941bb413faa3e30a2089c1132c8504be20e8100808f0f3417784bd0976011a08ec0e301cd044e270948081cf15c42b7810080ff01fc18f40cb8672005a063c737292502a61a082a10e4e1052052c1b10366017422e86d6813b1a1401f4091a8de58b436b405385fa0194029837901fa201c1e68023048e0d6406a82a702820cac8f08d3480a7019417e82470672014c36b875900ca008c1ac837702be322a029c339065e0bf40328023048e17e4313861f06b20ddc1e680a5094a014c0489273116e02a40658cef013a339a054cbc3013a2f2a052c339048e019417e802306b20ddc1e68053065e189c52b837e813b15a405740918622014e04e80530046091c1ac842700462e04123835904fe01942c580910c3e13e423786d68123091c0f48b7a80a70274011824704fe1a640488b7700a64e141528beb0b063012048c699048e008c13f8065035615a492a938b118222f424392710f02302436b91ff01222de2029c8c124e20244029409d8046091c13f835900ca130c0e1809d268a147c160883316ee00fc6028115014902769a28c191702303c0d58569022a3f9c7d7855503324cf4192818d1f3501463a784188053019419c8c1280470ccc06391ad035e4ba419d8023034a0d7c1e6802900a2005420993e50ae202a419b809d0aea39ea054ca81153e02444388825269a2332028c0510ae2054419a818314da172465d956880a301442b888fe80a3295c2e4870d058900a601180c7066600a41e6872f0d3e0194054805116dd031e34f80652c8a031a054c333005246b400a8023079a06bc048886b0f0202a45f08bdf0e1a15a49c88a968053008c1e6872f0d3e0194028802881970a8411081128053032c0148023079a4ba419d81af018e17e430f80e682271a540eb92f90aa64a8a073c2a1044205449518c5115ee315a065c02900460f34974833b035e02a45c58b890e1a19cc0a8856922c9031e01183cd25d20d8c03286d70eb2130ca818589126d00a6014830b0153008c1e6872f0d3e0194028402980460f34397869f235a0194014805115f500a601183cd0e5e1a7c032802900a31a0436a80e910964de2014c023079a06bc8d686b30151008e0d791ad0d66008c2bd858500a2031c113802915f602a65948b270e1a16d411280a88053019404280cb00a2008c2c280c7044e00a4397857b25d20cec0d780e717162e345c48729076e044c05788b124f6464c0804113818e15ec01185691711039e11092d1023a04543fa8c5728da19ccacb40cb804646b42c280c7044e00a4028858716422e0c065811d1861031e0148051235a16142c3857b018e032c0738c791662320c08e8b9881cf031c065802900a246b42c2858701ce29c455d8a85023a2b02063c065010a031c014857b022604bc2fc8c93018104be3978960805346b42c285870af6008c34f80650c3e582480c86d707ce0f142608029105d044e02880c70cea16d408991ad0b0a1c342b28765116622ac40d8823231e108c0978637167504be02891ad2ad22c1a063c1af018e1722089c3fb04424d3434d81cc818f032c02891ad0b0a15ec974833b035e087433e80e71776330c5a88653022a031c3a28cdc81cf014442c92e8819701940424051866646b42c2872f0b0e15ec01192e9067606bc032801501ce032c33c8b791822301c5f68565022a4d3405880511042207c41386d728da20643c087b52b0e1b7c2e4918d0eca068c08f823b1519032e0738065010a032a073c333235a00542c285870af6008c974833b00ca2dbc5ec822701ce187c0488b7b10e221cc0eb83b7104a1e140c340e796de089c08a801517b202c436b95870dbe047c76040cb866616142c3857b019617e430f8c9316f603045f4898317ed032e2c2872f0b0e15ec01180650dae5a9c9bc40918bf2187c41d4085865e304a011c72f235a0244032869f0d02)))) (q (q (ReplayFast.packedGroup 6 0x71c5f2811b17ce4e6c5ef81010e1e158426441cd8b1a046c5f386b306ae22f43c091788397158408041c782362f9c1a68a97066e2a5c08d8be70e0e1c9c9ce84f4808f073408d8be70e4e2f640e58bdf0aee089c2f988bf24f61f8408d8be70e4e2f640e38b7b039e2f8c0e58bdf0aee089c1db82410bf20d3408a850109fe1bac28f82e7008e1cfc5f241cb82362f9c34b81ca839f074c455915d039d074e337818d0385071e0e38be30cde073c45e878110ea04020e7c11b24622f9a0e3c1c7039b0cdc54b41c782362f9c5ec86970e4e071c30d8be10e1a19cca4841c782362f9c5ec86970e4e071c5f294830cf62a5a0e3c11b17ce2f6434b84f9038e2f7c0e5c5690a922a5a0e3c577008e167caa8950a8237046c2bd8bde8073075c34a80388237046c5f28585044e149c2c6858717b204042a289d717c612545b7411b80462f8c08d81c383862f7a08dc58717b21acc2c68493097e46b400a80b10b0a046a0e1c1010af61c3c2b78be709922dba0e0d44518a506fe17e80fc825f03dc9f2888a81ef03dc5ce407d8d3e01f2047c617011e54da031c38f078100ae03184fb08a60cb42078411055e00aa08cca690232272a089c113025d06e63af88ab22ba5a849188bb6836f071c69a416182c205cc69d41af8672002a0ccc05f091d05f6ab2955d0b65058674d81611d3105ae02f84d8822f38f40ca8e4681ef05ac7a7817d1c8d0146028856f150d014607b8117035e2a540288a912d422a2208bc051152222f43c081b7156501460cc8a8b035e2a5408b8697150a12b43488a8f0c82014414b86d70bf2187c31086231526072c38d82ef0a3e139208bc05103322a2c08b8c891505045e07b8a89035e045c54a41b78e1e2a1a08bc725150e480cb2640f7833215dc545405183322a2c2bc8a6d035e2a540cc8a8b0aee2a2439293b3118249c441191e7069e2a142328a8f00a201741e693fd1526295c4fe405194da06bc54a834f03322a2c2bb8a890e4a4ecc460927123ce208c5428465151e02c445e8781091a06dc01b80f727fa045c028832f015d06de5368a8501621bb20d7c1990af62a2a0ccc1af0b0a06620d7ca95035e45a454041af835e2a242678a9503560c7c3998a8712b22a4a0d7c4f3036d06660cc8a910b0e06ba0ccc199151206e45418565269222d40dec783161106e60dc8587150906e65448527037a2a3c0dc855d150e2c249e08710837b1a7c5448735037a014454396670f5506f639a83a70d3e2a2430d83cb150e097411188ad10ae09d20dcca890332076c54186810a4e1cf42c68a8f11420edc5438545077906de54a8a89150e06ac27441af950a124c172866f0ad2517c3ae8a810e0e09ac54941538e5a054a062c0c508a9056e0ad82ce835b0ac411840698fb60bda02bc06900ad06a63fc811502a206aca34419980462a4a0c6c5690ec503960728a470b65062e36a94310565044e0899643088644ea0aec6a30359019e0a388cf00cd055619a84d48297451c02f413981920032085c1cf1a82004a07cc3f501d2012207bc05f1dcd03aea8e93e500424d0418d40cf800e0ada063c007056207ea055c34d068e2dba049c0b117e101e6067823b051901a6125901704a63b1a028c07916f201445dd806922d22f2a034c0690b0a2ec203cc0c700a22eec0348bb101262f1c5d3856127fe22cc45588b5104645743c185851796495403c8b0505722e2a03cc06917624c7403c4069815601a45e580eb22d22de2075c0cb018f0cdc2e4406981262f1c0118bc90e0e03dc2fc80c7090e03ac034885481ef295c05585270e3e15a427240eb8156024c5e380231792149c2b48596818f024c5e38023179202ac0ec8b8b03b603aa055cbbb00a3024c5e380510155024e0498bcb05ae024c5e5938301262f2c5e480c701d7161c5cd40c781262f2c0758355160a031c5dd8459092602c42c28bb10236149c8f18f2a81d7031c5dd809317961acc93f8bc501d62f2431a860122a2149c5d8858922d62e6c58280b10852478c79740eb81264e0c5e540c7812602ae2bd8bca81271a2c337809b16f2024c3878ba68127024c455915d26be49545824093956615a45dd8577176219bcb5088bd0f0221d45d340798b062e6a028c079179215dc0718b8b01260cec1a3834f16f22c141e6815f00a2121203cc0790e0e15dc5c58bb10ae215e4b328b9a81272ec42e483370af22e6cb2c88bd0f0203dc5d3407981c62f2438385791736217c45e80698f02172419b854c8017002c014800505de01a44aa828480d3001401b8d35054e1ea2005c037054e001469a832b0dae001ca8482cd04da5482002c007012601a40c6814b054e001416682d105f60be40fa807900161554195943d039e15440f7845f27f901e602e836304b64762002c2a7000a01e40ae80c728160552002c005028202ac8f04005829603ac0fa8005015603f41bc804d02161b14365825681d703ac03480930b1503ae0498069029612bc25684ab018e01240a080f8818f0a9c06340cd85f60be402440c7a67a0572049c2a706a6524c1c9936d01fa14e4a5286f90cce0bec024838d012501a606382a700d20cac06682f902ba560c31c40cd8272063405591e1011101a609c82a7000e199c117822d00d20334075818b08be01240e7838d05960b44015836101ea4db2066c2a70cc2) (ReplayFast.packedGroup 6 0x309c60a93b5117a1e042b4915b1549029e00681570126029c66c8ceb015306a4ab440a782ae1f42049c00d0b0a15dc00880c1197e02169da88bd0f0201c6008856922b62b3201cc1ab02a900ae0e080d9182500460388039002200ac2b0870f17aa540457a4071805645a401cc00d005600442b0870f00e2021401c802b0b1a1bbc1cf85610126140c284831e812718148a740858056163403886ef073e15842a2914f0c0a029a038c085002200ac2b0870f012602a49da872702f622f493d8781269601c2054c02b0ac233640d581528127133c399831e810b004401585610e1e00e6613815701610046015856101521bbc8d680bf067603641a9800d0b0e1614055801118162fc4049934b022a00e441e884516f61e043da81d5034230740d28085015d02ae01580ab235a2d2c43b8c7a81571584387934b044a20f4321878128a102a62c28047001a029e01585610e425184605811503564f0a024d56306720bf40e9958303b100ae0f4802b03c61c3c0558725009215bc006834d273e19ec53d4049815607a40f080a903c6076c1a8800d069a04540658fe90af2029c02440ab83d2078c9dc80aa815307a40f1800d0ade02a400681e902ae15bc0f1870f01631c9c9cf867b154900ae015822103d2078c1a783f8805707a40f181e10056495445e878100e102ae0f080718ade1c3c9b1402b83d2078c1a78389117a1e040ed8579070e02ac12380710056451c842870f03d501c60f481e3069e0e2445e878103b615e41c380ab117e49ec26586990e1e003408a93d300e21bbc28f81a3016207ae2b793911585068e46187b303d2078c1a781db034606840a781a503a60d6c13e91852ca615bc61240ab848e024c2b780aa83d315ec0ed41e383c233640ed81e30ade0ce40068135022a0e1c7fd41e383c2336461380bb001907660ec837883c315dc0edcae127aa22ac8c781db16aa0afc675918326be30520edcae10cf6118460a93d5115645741428bbf245e09ac67541d981b203f20ebc0d506b1074e1c3804c83a30a9c16540d986ba01740e88d6b01b20ad45b341d180ba0d74a9680170aaa098a06cc26701b102fe9c18585017d073607e803f06ed02fe0e1872f0ef61aacb5b857b232a02fc0e741c1868606fa0c4d4890e2d02e66a78f8102ca40ea04fc91b01f901161a6834914fd010e021804516f629744d040998dea0ddc118809f038500fe19c8001007e02e4687805d06ba02e401f809902a20d9c0af832f027206ac675866f0ec622ac8c79569178504e60f0909a813330642b481ab2136155457381c1031100fe09c833900ba0d741b3800102be02e41978343013200fc1a6868504aa2dd201fd07f035600fa04ccc151dba4ea201fd07f007e0264a96920082730d1c197815122dd02e605c91ad000102e61ae8139118a0a6c02e8049124202e46e78ae6827300041ae927f06ce073402a839d235e04e20e7c9c5283606220e6c3b30eb21c4c1098b950539072e0e185a7000636120e3cbc3175a0e6c5dc41c38b4e1eba0dccda71a8d066e2d38149036a0bf4a82401b866a006a0c8c9bb2aca26920c1c2fd067203f2054c335015105d60f18a488297306c20e41438dae05d436a411b869a128a080c58d034a016c2cd40cb89e604543e140b586ba03ca00ec01d0dde19bc06580b519b606e43878ca0803b0074065c33715b50076065801d034a06ba00ec101003a4d7c606401d803a08fc05a8cdb02023224113857102a20d1c0c18ada820302d400e823f0af2007411f838719b62d3463e84d5181a31843f5814f0672013205ac813003b16342b481ab016a2d340808c7d0236303419a916919b600740008294803b1bbc337801c823702d49af8b4c816b02d4455918f11f230348ae925519b6011e023835300fd02d62b480b4820304040658579000256ba080c3510197303456d8bb7067e23b465040b5a2b62b6a055c14b1e59002e18c800a809309840c440478af61cbc142872f008e02ac00083530df60ebc05a40478092011c39785270a422eaa05ac73726ae1bec193912b1ff206440cd9099293e3caa055c7370e5e1512024c04906a600ac02486fb06a61cd439787370bea00041d794a903d615a4883404986a6155439786fb00020c9a023c737008e01242bd8ad2808f1cd439787370e32011c024805115b62b5c56c80ab26be29d2055c6010cde5a2410581d724e21784452858f0e81012619b80ca808f0d4c3c68339000a34d40d7836d01f9006e5b7811b17ce006c0248be10e1a039c264401b82362f9c0558be5008e2f8c0248be1016a0a5c0808bdf095a1b5c0798a970bf219cc35e93b5046e006a080c11b17ce0d340248be10ce6072c4fe40b582362f9c1a680ab17ca01245f086730e1a011c393801506b21a64917921b118222fc197927110c2564c5bd80fd05d61d0c2fc93b7044e5224b0140ab97c6046c5f393b500922f8445e878123fe04742b48bde80cb0194a864049838e2f945fd8a97038e2f9408085f90c4e18bc316811b17ce2f8c54b867b0e4e012414080ab1191012608d8be716f62f8c43d801505fa19ec348804708b225bc4b980f305160a24918834d118222543728879075a074435c848707a6050c05a804902460ec4ae381cd044d04060e38be5008e04045f1867f0d42019436841018202089c0e681c28203)) (q (ReplayFast.packedGroup 6 0xc7c1c5806280ff1ce42f48dba80f3220c0b48adc80db00641af836303a1013600c835f06c601140268759168a1ec40e1404d80320d7c0368045009a0d44a1e92b70bf201fc39e836301b2011c15380ff0f62558c0c9823d063e047c15d858b022217ec0a08b2f01f214c4398865b03c6173c30b8d4b01e6005c4cf8083142e03740cf8117026e01e2041c2830d0e01443e0811510f62b5a03fc01906be074c022d58300320d7c6d64019830602d43a48019007e03f45b2812526be50da00cc4490672006404180fc8033031c05a8449008e011407480db02c202dc03f85e50e7217a43c680190b15031e05a84490672027a05ad35f070e1d2402285770bea02d402e94372a5a0ce412740b58e920e1c0228339016a17bc00b8e85030244b205ac1b306e9011619c935f008e005c19b8044816300dc03e81d8810700dc11483630f1901f62d99521015100ce55880a8805f16a41c3802f2b7e1c12007c3192bd2003c1ad82ce805f15dc03e8033063257a4a9495650b4a16a41c394db057a35bc16380b501620efc0698281024e26542c6802f02ee235cb1b839114b23ba4930908d07aa1e1c16987970ada020a058c5a909b9024614682f704721fb482b967b20a500ce2d48387002e098c0198a5a80fb55942d483872b7e01ee101870480670e1c25b85ef10cd002603e80910a1e02c42bb848d006a156406384dd023a039c4da88670e0a0efc15e950900f60b1c2208177024e0bbc0049059213a43ec019908681cf0394a0440c78456348a048c07d091a024403e848d0af21ba40be8ab8812301f42bc86e90aee02445239227157102c603b81ae812301dc08e85770af20242055c03706ed02462a180910dd2266a048c4dd278a342a03bc5770af2168c03b955d2b0633dca8f809101ce345418c8c28812301dca8f958300fa168c2d385a902260174af483a307e22f3a03bc1b300ee02442d185a70b5215dc2bc80aa80ef01f42d185a70b5215dc2bc807700ba02ac1f880e7156102ae9f080ab065e08cc9f289652aaa044a055c04d002e006c0a5812e812317dcae58b2a80fb01f42d485a3025e555402e820080fb169c2d485a32b06547c01b80a50122044a01ccb7507362dca01ac18716722ae200ec57b00460004023801d0aaa155c11f803500fa00dc00e85872b060d8c0558d79007202a44c782c8815701f41aa801d008e05ec0ab8171044d01f60118285003a16142fa80370aaa161c11f817b01fa0dd4120955d03d6345451081c4806b001c04483b30e5e031caec8118803b090c01a8585047e011c011807d006e05ec0ab80b103ee02249f08153090e089c10c82430b0e0cec3bb835506be007400382d5267a004a00ec1a5050a00dc0f8820b0282016c166829f02ce2dec5de801d0546065200ec01d17e616dc600407d806e161c2c2823f02f6081c0b28155007201f405586df037a03e46d74207848600d601a80fc82cb008c00382850eee0d54103819514ce21342948165269a20748f842438b0a52241218aa106c623ca121c0370b0e090c9ee836304820c34b2e4243804602220cad63f1ff241249ee81951e5509061b68228847f16140118544833f27040b4901d20520b747d1406983fa01a20b2c70708d5047e196835f06550316a2283c280fb031403e4107860e008a049c073023e00b2018c1070061015e02b81650125059e0a883150ff21e0c3d985990492067a0b0c9a9015100c6018817302ce0584780900a84771d2c02c423794f202a2119c951002d08c6345866f24364da43928b74802b0a0c1988014845b0b0ca05956e801b3f74006414382860032056c0ad0019002e005800c80fb01f400641af835e00320dbc1b70019019e35980668317062c006404980920032114c25b0019047608e800c800b00140064227874e0032112c4350019057e0af800c82c7058c006409181220032011c02300190296052800c8447587400640a381460032029c053001900a6014800c806b00d400641e583ca0032071c0e300190886119800c843f118c006415d82ba003210dc409001901c6038800c806f00dc00642179abe0032004c009001900e601c800c842b35dc00641dd83ba0032109c445001908464c2800c81130224006420f887e0032106cd3500190426084800c80cb0194006420b88ba0032102c42f0019080641c800c83ff0f3400640118022003205bc6b3016d07e6403800c83ef591400641f5991200320f9d243001907c69fe800c83df579400641eb872e00320f4c6b3271d078e43e800c83c320fc00641dba3ae0032050c0a100190756359863c837b18ac00641a98c4e00320d1c61f00190686351800c82f71a7c00641578d0200320aac67f0019054e25c800c81971acc31f40b18daa0032055c6d1001902a636b800c808b011402840a786c6070c3aa40678292019a049c7e70c9d02162d48d7880570d0c01540358af600d2038c037182501261e6848c807300dc28c4011806e2b7a006c011009200e43778707001a15ec65f93b5117a1e045da8acc809300440498c9f007203043778071116a15a40de4039801a004401c826b197e012404280c08093012401cc01117fe029c8d680111682029c008821b014e161c04980a9007231ea054c00d014e02fc19d80a8814f029c2bc800d00222ffc65f8c7304864e12053c00d014e) (q (ReplayFast.packedGroup 6 0x9600180370cc2196c0148047031600941064029807e013ca6d8ae7005a000c027816300660144014826704e609bc0ee85748053000c014835880a3536c550804f808a00b40a081bb0222536c00188f3003a000c1ac80630ae90136251885f009900b6001802d0282017407d82012aa900b60168043800606ba016d4db005a010ca2283c9000600741ac81f50849010e01980432956011c00181990b160884ac4404780060222021d4db0332344cac4403380060072016c003005a07bc01980358006088a019c003003a36fa016c02d2b12536c0b5402d80060022007cd4f017205b40bf8f468007000c0168577070e00d402182ef008e077c382952d010e511401981cf10d2003c08185ef080601cc2a54047800600b402182ef2a1200d2021c0352b0600d4aa78003006a0e1c016804500ba57a45e7807f00ed00d60018577070e00d49f080431a8e35ec07b4043800600fe1c38035000e06c411680768067000c1c38a2b005b000c2d48003020a00bc01a402586422262001c003000200b40018025008e009c00b4025802e000c0168047050a00940d28587009a124c2b48c77116a1e0c2ce402d80060004012802d006647840a081b88067000c0128045007200b400b828500ba4cf491c803f00b600cc8a580cb092e006caa78a2c807f016c0b54039800e04f407f402d8aba00940228003002e009c11a84a2805703f443688f2804b000c00081d9000e009409e8555021d0096012886700060002012c003000200d40ef954b0bdd000e001802b004a00fc02f805b0056000c01a40258056009402a80bf00720d7c28a827d057a00b201fc0250686000c015802512fa1454550803ba4720d7c04981c3012d000e0158025000648e499e82fd06be01740e58099017e07040c4938d0eb2024c2c5882919d20b3c2e685cf0aea23cca22808f0755000e015803b29b62a84012802b0076536c2a8804f019e1cbc17e81cd06b2091c399855d0e6206142c582c7007e1cf4a2280df090209c411b89bb13d608ec09385750086000c0d580f311d2283c0488e52809f0ce4012403b80560f0c5b588f1000615d201cc72f00d900ae015814f004a0cbc39e803906760d7c18c8343020e17d401d866f009e332c5728c1917861cb405d935d043a0a8408a87f70fea1fe493987c50fc21ecc45b82e7033a3cfc0b9816f015e0724122404f835615a409c403b804a00e418c834306760cbc345866f013608c436d870f240e22f43c0818d018100e600c82fd017e009401f802b01320d0c1bb82cf031206940e580d126f2032438c8051038e1a2c8cc803916ed00ae012802b06320062015d509004a0af401f802b007600f69c1938d0eb203d493b95e914c211040ac952517a602542c5955308ea09e201dd5092706009401f82bd2b061852015c343004b009417e81d8804b00ac0a0933d007a00ec086802503ce4e343988058807b1c5439782d4807700ac38a803b0e660b5201dc02b06fa050402e8045037e0d640a685fb23c20bf4a6d81c30b1611641d48441048e005c4b88aed133e2394077849b033e037409b8b5b022d00ae05e80450056005c47280ef09464ed44618783007a147c080402b8b0a041a001c02b002a00ec243804f006e000a027c2fd000e00ac2aa8015090e076401f804f005a08ec574402d818a2a82001c2210152162c3a7800303b100ae00a802d011200ec110802b0b1500b601d8057005a010e060832f0aba0ce4342804318320f945bb4043808623b40284043a66e49cc45b812c805b015c000803f0aaa00542ae803b00ce0bf424e81ab0e7a121c486938d01e623a40a88185005a07f484c8043032d019e19c80578aaa0054025404d866e1fea025c1d9060a043a016c13329b603c200ac02d00ba101401d8487267a00541af83630b1615540f0804b287605042fd817902161a0c228813b00f2005a025c36306be011499e81c303ae00f416486af050a005c075802709461c74293852d15460a8a00ac02d002a15540008093013d005617e802d27c201140039239267a070c202803b090e162c2aa82210126027424e8b2f036a048c00a81ad271a23cc3ac8067059e4734a229614802b0bf439e804500ba45fc16482ab0552581400a86af0276004c075804a802b09fc1048d5b002a120c24082870d0607a200ac6b71afe005402b828c805b121c026802d27120a12016c487009a4e24243803b0b0601142ae802d06760d64031849317ea08d40ba8c7480c7055c0f9402d809a018c91c855501fa001c09e8363005a0332031d389000101360e5819b0292030c99e92391b0a03841f08121000e0fac16482ab05521d4c009813b009500ee2c2801d0076018c026407f88ae28b4a934063803a124c03184d70aa2155c37c86f30076121c2c38955265e46949ee88f3014e299c0ca406d800e06b40fd4063820e007401d8587000204d40318285092606ac533909900ba4cf44c4819506fa254a031c0470002155403188671ade077a031c01d008e57a42aa8001000e121c2c3805d267a48e41e280630eee0d5400b830f02560c0c0ea8da280c7161c0008135050a55742aa85691a2901369c18284808b011400c835f03a600641a8806d23960d7ca1e804d06c60364023933d24720a9c06a811f0bf605041be86610cce08bc8f0820d002e01e40ea807f0bc6) (ReplayFast.packedGroup 5 0x402180450003000c00e800700120004002800305fa07e407e40098002072c1b48003000a29840d68759035214c4ac182ce80030014001800b0002553c01a8008801700140058087011a57a42ac855515de000c01b801d1852005c67182150012006c1428567083a345410b815d06b1002e00295e90ab21554001803702b203d403083fd028e03ec0549411015a04fa003c0030086003c1088005001603d493b844106b200346b781a1084205542f889a5048e056404094db2bd2298400380890aaa155c17e80710686085c067858b007a2194398845904765abc0f3899503da00443e5828f0faa1e6405983dd1c26069c3ee4011934a00447e78c9913da05dc76c8fa902522d6a008c9950006063c3ea879901660f743ee81a71d5a04a476d400f800e000c00780888017001c00180890016003e17e815e8017001c00180890e7a0014021855504220bf40298071068617d42c589b1044256d40c88a1d00d23232003c48d000a001c07a800b001e35bc93b807a801f0064005c005000e03d4007800b24ed003e00380050006002c6b78359042200bc10d80a901da0bbc0a2806a80170014001800a800f001401785770e0a000c01b80052b6a01f405881e50155001600380110052000c00281ff00922262002c0030022008c00780050026055c1a182128027000c0088023001e004c17e834302be00ec2ba897c8027003c1af80290786001e0018011004600dc0028013288a00a400382fd2ac604c41ac81a1014200341908075124e068c054401380064f94070951d02ae038c0458225043e084a008c00f00220004014838701ed0046008800f000216a40018037001e02a4a8e802127ca0da401480a50a620b3c1c38701230900460078029000600dc0089445002600542c680a905de007c4ad90230aee0e744cc83c903320d6c3b689b103fa00c417680e50211007e1c380158002003a009c0110052350a007c029002a225c0029373000600dc0078363059a0b241548033004a0d640d081430b52021499e820f02aa004a007c003003a003c1c3801e801f005400293730052035c007811b01dd007e0148015112e00e40154015800a4dcc0148003288a012c9f2951d02ae007c045932f044a005c07784a3069a0094007838716d600540374025800608141ac40058cc2000c0028321036d0016002801180520f0a002c00500521984001802506be00dc17e801100ca02640ad4025804a000c0ff402580064cf412080a2800b00a40018037004a0694ab0802d000208341148487000a010407f8285046603dc02d8575004e167400e81e122f60132016c025000600dc330865b03b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36321 : (runProg 6 (evenMask 217) (s36321,get4 s36321 0) p36321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h90 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36321 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7295,(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R Z4579 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z5548 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,Z6682,Z2671,Z2671⟩⟩,⟨⟨Z175,Z3809,Z7462,Z175⟩,⟨Z1182,(R (R Z5088 u86 86) u91 91),Z1182,Z1182⟩,⟨(R u111 Z2021 111),Z5732,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2782 117),Z6851,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4188 u86 86),Z7728,(R u65 Z430 65)⟩,⟨(R u90 Z1436 90),(R Z5213 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2215 u47 47),Z5958,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),Z6985,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4386,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u1 Z1668 1),(R Z5430 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2435 111),(R (R Z6290 u64 64) u128 128),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3331,Z7141,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,Z7334,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4619,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨Z2698,Z6733,Z2698,Z2698⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3860,Z7499,(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5109 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,(R Z5758 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2835 117),Z6892,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4233,Z7777,(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨Z2243,(R (R Z6026 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u57 Z3003 57),Z7020,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4419,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1750,(R Z5463 u91 91),Z1750,Z1750⟩,⟨(R u111 Z2482 111),Z6370,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3424,Z7182,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,(R (R Z7382 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,Z4680,Z1099,Z1099⟩,⟨Z1965,(R Z5671 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z6769,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3884,(R (R Z7596 u64 64) u128 128),(R Z333 u79 79)⟩,⟨(R u90 Z1328 90),(R Z5143 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2078,(R Z5787 u106 106),Z2078,Z2078⟩,⟨Z2891,(R (R Z6916 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z583 68),(R Z4328 u91 91),Z7823,(R u68 Z583 68)⟩,⟨Z1566,(R Z5273 u106 106),Z1566,Z1566⟩,⟨Z2285,Z6142,Z2285,Z2285⟩,⟨(R Z3073 u64 64),Z7053,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4510,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5491 u91 91),Z1805,Z1805⟩,⟨Z2560,Z6462,Z2560,Z2560⟩,⟨Z3527,Z7219,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,Z7423,(R u68 Z159 68)⟩,⟨Z1158,Z4717,Z1158,Z1158⟩,⟨(R Z1998 u47 47),Z5699,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2745 117),Z6813,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4142 u86 86),Z7665,(R u68 Z371 68)⟩,⟨Z1355,(R Z5174 u86 86),Z1355,Z1355⟩,⟨Z2149,Z5842,Z2149,Z2149⟩,⟨(R u57 Z2918 57),Z6938,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4357 u91 91),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1637 96),Z5302,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2360 62),Z6214,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7094 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z956,(R Z4553 u106 106),Z956,Z956⟩,⟨(R u4 Z1837 4),Z5526,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R (R Z6566 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3575,(R (R Z7256 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7299,(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4587 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z5554,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2675,(R (R Z6698 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z207 65),Z3828,Z7468,(R u65 Z207 65)⟩,⟨Z1195,(R (R Z5093 u86 86) u91 91),Z1195,Z1195⟩,⟨Z2031,Z5737,Z2031,Z2031⟩,⟨(R u53 Z2807 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z464 u26 26),Z4198,Z7737,(R Z464 u26 26)⟩,⟨Z1450,(R Z5218 u91 91),Z1450,Z1450⟩,⟨(R u111 Z2221 111),Z5974,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2948 57),Z6994,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4395,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1698 65),(R Z5447 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2444 111),Z6306,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3351,Z7159,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,Z7348,(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z4656,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,Z5585,Z1948,Z1948⟩,⟨Z2704,Z6738,Z2704,Z2704⟩⟩,⟨⟨Z281,Z3868,Z7535,Z281⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5114 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2059,(R Z5770 u106 106),Z2059,Z2059⟩,⟨(R u117 Z2845 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4241,Z7787,(R u4 Z554 4)⟩,⟨(R Z1497 u125 125),Z5252,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2249,Z6042,Z2249,Z2249⟩,⟨(R u57 Z3013 57),Z7027,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4473 u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z1763 u106 106),(R (R Z5469 u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u111 Z2489 111),Z6402,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3456,Z7190,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R (R Z7391 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,Z4690,Z1130,Z1130⟩,⟨Z1969,Z5676,Z1969,Z1969⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3915 u91 91),(R (R Z7617 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u90 Z1335 90),(R (R Z5150 u86 86) u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2083,Z5799,Z2083,Z2083⟩,⟨Z2898,Z6921,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z590 68),(R Z4333 u91 91),(R (R Z7836 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u15 Z1570 15),Z5279,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2291 u106 106),Z6162,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3078 u64 64),Z7060,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4520,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1815,(R Z5496 u91 91),Z1815,Z1815⟩,⟨Z2585,Z6486,Z2585,Z2585⟩,⟨Z3536,(R (R Z7226 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,Z7435,(R u68 Z163 68)⟩,⟨Z1164,Z4726,Z1164,Z1164⟩,⟨Z2004,Z5706,Z2004,Z2004⟩,⟨(R (R u117 Z2752 117) u125 125),Z6823,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4153 u86 86),(R (R Z7677 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1367,(R Z5179 u86 86),Z1367,Z1367⟩,⟨Z2158,Z5847,Z2158,Z2158⟩,⟨(R u57 Z2927 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4366 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1644 96),Z5307,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6234,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩,⟨⟨(R Z968 u91 91),(R Z4564 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5532 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,Z6602,Z2647,Z2647⟩,⟨Z3582,(R (R Z7264 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7303,(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4599,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5566,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2680,Z6715,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z3835,Z7475,(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R (R Z5098 u86 86) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2035,Z5744,Z2035,Z2035⟩,⟨(R u53 Z2817 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4213 u106 106),Z7750,(R u15 Z500 15)⟩,⟨(R Z1471 u61 61),Z5224,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨(R u57 Z2954 57),Z7003,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4402,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1720,(R Z5451 u91 91),Z1720,Z1720⟩,⟨Z2467,Z6322,Z2467,Z2467⟩,⟨Z3357,(R (R Z7172 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3707,(R (R Z7361 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),Z4664,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1954,Z5658,Z1954,Z1954⟩,⟨Z2709,Z6751,Z2709,Z2709⟩⟩,⟨⟨(R u15 Z301 15),Z3876,(R (R Z7566 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u90 Z1315 90),(R Z5132 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2067,(R Z5775 u106 106),Z2067,Z2067⟩,⟨Z2857,Z6906,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z561 4),Z4252,Z7797,(R u4 Z561 4)⟩,⟨(R u14 Z1508 14),Z5261,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2258,Z6094,Z2258,Z2258⟩,⟨(R u121 Z3027 121),Z7037,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4488,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1773,(R Z5475 u91 91),Z1773,Z1773⟩,⟨Z2498,Z6418,Z2498,Z2498⟩,⟨Z3464,Z7194,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,Z7400,(R u4 Z150 4)⟩,⟨Z1141,Z4696,Z1141,Z1141⟩,⟨Z1973,Z5688,Z1973,Z1973⟩,⟨(R u53 Z2735 53),Z6786,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4121 u86 86),(R (R Z7632 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u90 Z1339 90),(R (R Z5156 u86 86) u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u121 Z2123 121),Z5806,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),Z6926,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4345 u91 91),(R (R Z7848 u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1581 96),Z5292,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6174,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R Z3099 u128 128),Z7070,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z917,Z4533,Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5502 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6514,Z2607,Z2607⟩,⟨Z3542,Z7236,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3791,(R (R Z7443 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1172,(R Z5062 u86 86),Z1172,Z1172⟩,⟨Z2009,(R Z5712 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2757 53),Z6830,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4168 u86 86),Z7688,(R u1 Z392 1)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5186 u86 86),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2162,Z5859,Z2162,Z2162⟩,⟨(R u121 Z2932 121),Z6967,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4374,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5420 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6253,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7123,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4568 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5538,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6638,Z2661,Z2661⟩,⟨Z3589,Z7274,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7321,(R u65 Z25 65)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1931,Z5571,Z1931,Z1931⟩,⟨Z2692,Z6722,Z2692,Z2692⟩⟩,⟨⟨Z228,Z3841,(R (R Z7482 u64 64) u128 128),Z228⟩,⟨(R u96 Z1226 96),(R Z5104 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2045,Z5751,Z2045,Z2045⟩,⟨(R u53 Z2821 53),Z6885,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4220,Z7759,(R (R Z540 u79 79) u91 91)⟩,⟨Z1476,Z5229,Z1476,Z1476⟩,⟨(R u111 Z2233 111),Z6010,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z2999,Z7009,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z719 15),Z4410,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1734,(R Z5457 u91 91),Z1734,Z1734⟩,⟨(R Z2476 u47 47),Z6342,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3382,Z7178,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3713,Z7365,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨Z1961,(R Z5666 u106 106),Z1961,Z1961⟩,⟨Z2715,Z6759,Z2715,Z2715⟩⟩,⟨⟨(R Z328 u79 79),Z3880,Z7584,(R Z328 u79 79)⟩,⟨(R u90 Z1322 90),(R (R Z5138 u86 86) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2072,(R Z5780 u106 106),Z2072,Z2072⟩,⟨(R Z2880 u64 64),Z6910,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4322 u91 91),(R (R Z7807 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5267,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2268,Z6121,Z2268,Z2268⟩,⟨(R u121 Z3039 121),Z7044,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5480 u91 91),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,Z7198,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3762,(R (R Z7410 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1154,Z4707,Z1154,Z1154⟩,⟨Z1977,Z5694,Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z6798,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4130 u86 86) u91 91),(R (R Z7651 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1346,(R Z5161 u86 86),Z1346,Z1346⟩,⟨Z2138,Z5813,Z2138,Z2138⟩,⟨(R Z2911 u128 128),Z6934,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4353 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5297,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6194,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3103 u128 128),Z7076,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z940,Z4544,Z940,Z940⟩,⟨(R u4 Z1831 4),Z5521,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6546,Z2611,Z2611⟩,⟨Z3547,Z7248,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,Z7455,(R u68 Z171 68)⟩,⟨Z1178,(R Z5067 u86 86),Z1178,Z1178⟩,⟨Z2013,Z5718,Z2013,Z2013⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6839,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4177 u86 86),(R (R Z7711 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5208 u91 91),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2210 u47 47),Z5867,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),Z6976,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z668 14),Z4380,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5425 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6270,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R u111 Z3257 111),Z7133,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4574 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z5544 u106 106),Z1871,Z1871⟩,⟨Z2666,Z6658,Z2666,Z2666⟩,⟨Z3595,(R (R Z7286 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7296,(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R Z4580 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z5550 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2672,(R (R Z6685 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z176 1),Z3823,Z7463,(R u1 Z176 1)⟩,⟨Z1186,(R (R Z5090 u86 86) u91 91),Z1186,Z1186⟩,⟨(R u111 Z2023 111),Z5733,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2785 117),Z6852,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4194 u91 91),(R (R Z7729 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1438 96),(R Z5215 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u111 Z2216 111),Z5962,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6991 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u14 Z676 14),Z4388,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u65 Z1689 65),(R Z5443 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6294,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3337,(R (R Z7144 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7339,(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),Z4650,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1945,Z5580,Z1945,Z1945⟩,⟨Z2699,Z6734,Z2699,Z2699⟩⟩,⟨⟨(R Z277 u86 86),Z3861,(R (R Z7511 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u57 Z1250 57),(R Z5110 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2055,(R Z5760 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2836 117),Z6894,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z546,Z4234,(R (R Z7781 u64 64) u128 128),Z546⟩,⟨Z1487,(R Z5248 u106 106),Z1487,Z1487⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,⟨(R u57 Z3010 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4420,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1760 u106 106),(R (R Z5464 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2484 111),Z6374,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3427,Z7183,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,Z7383,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,Z4682,Z1100,Z1100⟩,⟨Z1966,Z5673,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z6770,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3885,Z7601,Z334⟩,⟨(R u90 Z1329 90),(R Z5144 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2080,Z5796,Z2080,Z2080⟩,⟨Z2892,Z6917,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4329 u91 91) u106 106),(R (R Z7826 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u15 Z1567 15),(R Z5274 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2287,Z6146,Z2287,Z2287⟩,⟨(R Z3074 u64 64),Z7056,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z859,Z4512,Z859,Z859⟩,⟨Z1808,(R Z5493 u91 91),Z1808,Z1808⟩,⟨Z2576,Z6466,Z2576,Z2576⟩,⟨Z3528,Z7220,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,Z7428,(R u68 Z160 68)⟩,⟨Z1160,Z4718,Z1160,Z1160⟩,⟨(R Z2001 u47 47),Z5701,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2747 117),Z6816,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4145 u86 86),(R (R Z7666 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1358,(R Z5175 u86 86),Z1358,Z1358⟩,⟨Z2151,Z5843,Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z6940,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4358 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1638 96),Z5303,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u14 Z2361 14),Z6218,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7095,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4554 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),Z5528,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z6581,Z2639,Z2639⟩,⟨Z3577,Z7259,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7300,(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z4588 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5555,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2677,(R (R Z6709 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z208 65),Z3829,Z7470,(R u65 Z208 65)⟩,⟨Z1198,(R (R Z5095 u86 86) u91 91),Z1198,Z1198⟩,⟨Z2032,Z5740,Z2032,Z2032⟩,⟨(R u53 Z2808 53),Z6869,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u90 Z469 90),Z4200,(R (R Z7740 u64 64) u128 128),(R u90 Z469 90)⟩,⟨Z1461,(R Z5219 u91 91),Z1461,Z1461⟩,⟨(R u111 Z2222 111),Z5978,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2949 57),Z6996,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4396,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1700 65),(R Z5448 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6310,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3352,(R (R Z7162 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R (R Z7352 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z4658,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,(R Z5653 u106 106),Z1949,Z1949⟩,⟨Z2705,Z6739,Z2705,Z2705⟩⟩,⟨⟨(R u15 Z289 15),Z3873,(R (R Z7551 u64 64) u128 128),(R u15 Z289 15)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5128 u86 86) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2062,(R Z5771 u106 106),Z2062,Z2062⟩,⟨(R u117 Z2846 117),Z6901,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4242,(R (R Z7790 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1498 u125 125),Z5255,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2252,Z6054,Z2252,Z2252⟩,⟨(R u57 Z3014 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4474 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1764 u106 106),(R (R Z5470 u91 91) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2491,Z6406,Z2491,Z2491⟩,⟨Z3460,Z7191,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R (R Z7394 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z4692,Z1134,Z1134⟩,⟨Z1970,Z5677,Z1970,Z1970⟩,⟨(R u53 Z2728 53),Z6782,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3930,(R (R Z7622 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u90 Z1336 90),(R (R Z5151 u86 86) u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u57 Z2086 57),Z5801,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,Z6923,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z592 68),(R Z4334 u91 91),(R (R Z7839 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1571,Z5281,Z1571,Z1571⟩,⟨(R Z2292 u106 106),(R (R Z6165 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3086,Z7062,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z899 90),Z4528,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1816,(R Z5498 u91 91),Z1816,Z1816⟩,⟨Z2598,(R (R Z6490 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3538,Z7228,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,Z7438,(R u68 Z164 68)⟩,⟨Z1165,Z4728,Z1165,Z1165⟩,⟨(R u111 Z2005 111),(R Z5708 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2753,Z6825,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),(R Z4154 u86 86),(R (R Z7681 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1394,(R Z5180 u86 86),Z1394,Z1394⟩,⟨Z2159,Z5849,Z2159,Z2159⟩,⟨(R u57 Z2928 57),Z6949,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4367 u91 91),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u62 Z2365 62),Z6242,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7114,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4565 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),Z5535,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,(R (R Z6626 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3583,Z7268,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R (R Z7306 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4600,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨Z2681,Z6716,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R (R Z7478 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),(R (R Z5099 u86 86) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2038,Z5746,Z2038,Z2038⟩,⟨(R u53 Z2818 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4214 u106 106),(R (R Z7753 u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R Z1472 u61 61),(R Z5225 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u111 Z2226 111),Z5994,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2974 121),Z7004,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4406,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1724,(R Z5453 u91 91),Z1724,Z1724⟩,⟨Z2469,Z6326,Z2469,Z2469⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3708,Z7362,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,Z4670,Z1077,Z1077⟩,⟨Z1955,Z5662,Z1955,Z1955⟩,⟨Z2710,Z6752,Z2710,Z2710⟩⟩,⟨⟨Z304,Z3877,Z7574,Z304⟩,⟨(R u90 Z1316 90),(R Z5134 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2068,(R Z5776 u106 106),Z2068,Z2068⟩,⟨Z2859,Z6907,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),(R Z4314 u91 91),Z7798,(R u4 Z563 4)⟩,⟨(R u62 Z1509 62),Z5262,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2264,(R (R Z6098 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z3028 121),Z7038,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4492,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1776,(R Z5476 u91 91),Z1776,Z1776⟩,⟨(R Z2506 u128 128),Z6422,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3465,Z7195,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3758,Z7404,(R u4 Z151 4)⟩,⟨Z1146,Z4698,Z1146,Z1146⟩,⟨Z1974,Z5690,Z1974,Z1974⟩,⟨(R (R u53 Z2736 53) u61 61),Z6787,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4122 u86 86),Z7639,(R u4 Z351 4)⟩,⟨(R u90 Z1340 90),(R Z5158 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u121 Z2125 121),Z5807,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,Z6927,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z605 14),(R Z4346 u91 91),(R (R Z7851 u64 64) u128 128),(R u14 Z605 14)⟩,⟨(R u96 Z1583 96),Z5293,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6182,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3100 u128 128),Z7071,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z924,Z4537,Z924,Z924⟩,⟨(R u4 Z1825 4),(R Z5503 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,(R (R Z6530 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3543,(R (R Z7237 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3792,Z7444,(R u68 Z168 68)⟩,⟨Z1175,(R (R Z5063 u86 86) u106 106),Z1175,Z1175⟩,⟨Z2010,(R Z5713 u106 106),Z2010,Z2010⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6834,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4169 u86 86),(R (R Z7696 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1418 u26 26),(R Z5187 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2189,Z5861,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z665 14),Z4375,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5421 u91 91) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u109 Z2376 109),Z6254,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7124,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4569 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z5539,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,Z6646,Z2662,Z2662⟩,⟨Z3591,(R (R Z7277 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7323,(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),Z4609,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,Z5572,Z1935,Z1935⟩,⟨Z2693,Z6727,Z2693,Z2693⟩⟩,⟨⟨(R u14 Z243 14),Z3854,(R (R Z7485 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R u96 Z1228 96),(R (R Z5105 u86 86) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2047,(R Z5754 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2822 53),Z6886,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4226,(R (R Z7762 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1479,Z5231,Z1479,Z1479⟩,⟨(R u111 Z2234 111),Z6014,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3000 57),Z7012,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4412,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,(R Z5458 u91 91),Z1735,Z1735⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3413,Z7179,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3716,Z7366,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z4676,Z1090,Z1090⟩,⟨Z1962,(R Z5667 u106 106),Z1962,Z1962⟩,⟨Z2716,Z6760,Z2716,Z2716⟩⟩,⟨⟨(R Z329 u79 79),Z3881,(R (R Z7587 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R u90 Z1325 90),(R Z5139 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2073,(R Z5782 u106 106),Z2073,Z2073⟩,⟨(R Z2881 u64 64),Z6911,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4324 u91 91),(R (R Z7811 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1553,(R Z5268 u106 106),Z1553,Z1553⟩,⟨Z2274,Z6122,Z2274,Z2274⟩,⟨(R Z3050 u91 91),Z7048,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z843 65),Z4500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5488 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7201 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,Z7412,(R u4 Z156 4)⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨Z1978,Z5695,Z1978,Z1978⟩,⟨(R u117 Z2741 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4133 u86 86),Z7656,(R u68 Z365 68)⟩,⟨Z1347,(R Z5162 u86 86),Z1347,Z1347⟩,⟨Z2140,Z5815,Z2140,Z2140⟩,⟨(R u57 Z2914 57),Z6935,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4354 u91 91),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1633 96),Z5298,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6198,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3104 u128 128),Z7077,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z941,Z4549,Z941,Z941⟩,⟨(R u4 Z1833 4),(R Z5522 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6550,Z2613,Z2613⟩,⟨Z3548,Z7250,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,Z7456,(R u68 Z172 68)⟩,⟨Z1179,(R Z5069 u86 86),Z1179,Z1179⟩,⟨(R u111 Z2014 111),Z5721,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6844,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4178 u86 86),(R (R Z7717 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5210 u91 91),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R Z2212 u47 47),Z5870,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2938 121),Z6978,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4382 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1659,(R Z5426 u91 91),Z1659,Z1659⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6274,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4576 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5545 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,Z6666,Z2667,Z2667⟩,⟨Z3596,(R (R Z7289 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7297,(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z4585 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5552,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2673,(R (R Z6686 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z3826,Z7464,(R u65 Z202 65)⟩,⟨Z1189,(R (R Z5091 u86 86) u91 91),Z1189,Z1189⟩,⟨Z2026,Z5734,Z2026,Z2026⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6855 u64 64) u128 128),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z436,(R Z4196 u91 91),(R (R Z7732 u64 64) u128 128),Z436⟩,⟨(R u96 Z1439 96),(R Z5216 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z677 14),Z4393,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u65 Z1692 65),(R (R Z5444 u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6298,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3339,(R (R Z7151 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R (R Z7342 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z4652,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1946,Z5581,Z1946,Z1946⟩,⟨Z2700,Z6736,Z2700,Z2700⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3862,Z7518,(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1251 57),(R Z5111 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2056,(R Z5768 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2843 117),Z6896,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4238,Z7783,(R u4 Z548 4)⟩,⟨(R Z1495 u125 125),Z5249,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2247,Z6034,Z2247,Z2247⟩,⟨(R u57 Z3011 57),Z7023,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z758,Z4469,Z758,Z758⟩,⟨Z1761,(R (R Z5466 u91 91) u106 106),Z1761,Z1761⟩,⟨(R u111 Z2485 111),Z6394,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3428,Z7184,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3724,Z7384,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z4683,Z1101,Z1101⟩,⟨Z1967,Z5674,Z1967,Z1967⟩,⟨(R u53 Z2724 53),Z6775,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R (R Z7604 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u90 Z1330 90),(R Z5145 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2081,Z5797,Z2081,Z2081⟩,⟨Z2895,Z6919,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4330 u91 91) u106 106),(R (R Z7829 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1568,(R Z5276 u106 106),Z1568,Z1568⟩,⟨(R Z2289 u106 106),Z6150,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3075 u64 64),Z7058,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R Z4513 u106 106),Z864,Z864⟩,⟨Z1813,(R Z5494 u91 91),Z1813,Z1813⟩,⟨Z2581,Z6470,Z2581,Z2581⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,Z7430,(R u68 Z161 68)⟩,⟨Z1161,Z4719,Z1161,Z1161⟩,⟨(R Z2002 u47 47),Z5702,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2748 117),Z6818,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4150 u86 86) u106 106),Z7671,(R u68 Z373 68)⟩,⟨Z1362,(R Z5177 u86 86),Z1362,Z1362⟩,⟨Z2154,Z5844,Z2154,Z2154⟩,⟨(R u57 Z2921 57),Z6941,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4359 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1640 96),Z5304,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2362 62),Z6226,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7096,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z966,(R Z4556 u106 106),Z966,Z966⟩,⟨(R u68 Z1848 68),Z5529,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2644,Z6594,Z2644,Z2644⟩,⟨Z3579,Z7260,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7301,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4596,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z5556,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,(R (R Z6710 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R (R Z7473 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z5096 u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,Z5742,Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z6870,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4206,Z7744,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1469 u61 61),(R Z5221 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6997,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u15 Z708 15),Z4398,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1706,(R Z5449 u91 91),Z1706,Z1706⟩,⟨Z2454,Z6314,Z2454,Z2454⟩,⟨Z3353,(R (R Z7166 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7353,Z35⟩,⟨(R u117 Z1067 117),Z4660,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,Z5654,Z1950,Z1950⟩,⟨Z2706,Z6744,Z2706,Z2706⟩⟩,⟨⟨(R u15 Z290 15),Z3874,Z7562,(R u15 Z290 15)⟩,⟨(R u121 Z1279 121),(R Z5129 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,(R Z5773 u106 106),Z2064,Z2064⟩,⟨(R u117 Z2847 117),Z6902,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4249,(R (R Z7793 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R Z1499 u125 125),Z5257,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z6062,Z2254,Z2254⟩,⟨(R u57 Z3015 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4476 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R (R Z5472 u91 91) u106 106),Z1765,Z1765⟩,⟨Z2493,Z6410,Z2493,Z2493⟩,⟨Z3462,Z7192,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z4693,Z1135,Z1135⟩,⟨Z1971,Z5679,Z1971,Z1971⟩,⟨(R u53 Z2729 53),Z6783,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3934 u106 106),(R (R Z7626 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u90 Z1337 90),(R (R Z5153 u86 86) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2105 u45 45),Z5802,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z2904,Z6924,Z2904,Z2904⟩⟩,⟨⟨Z595,(R Z4342 u91 91),(R (R Z7842 u64 64) u128 128),Z595⟩,⟨(R u15 Z1572 15),Z5282,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2293,(R (R Z6166 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3092,Z7064,Z3092,Z3092⟩⟩,⟨⟨(R u90 Z905 90),Z4529,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1817,(R Z5499 u91 91),Z1817,Z1817⟩,⟨Z2599,Z6494,Z2599,Z2599⟩,⟨Z3539,Z7229,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,Z7439,(R u68 Z165 68)⟩,⟨Z1166,(R (R Z5058 u86 86) u91 91),Z1166,Z1166⟩,⟨Z2007,(R Z5710 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z384,(R Z4164 u86 86),(R (R Z7684 u64 64) u128 128),Z384⟩,⟨Z1403,(R Z5182 u86 86),Z1403,Z1403⟩,⟨Z2160,Z5851,Z2160,Z2160⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6958 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4368 u91 91),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 Z1649 96),Z5311,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u14 Z2366 14),Z6246,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z970,(R Z4566 u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),Z5536,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6630,Z2659,Z2659⟩,⟨Z3585,Z7272,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7311,(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4604,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1926,Z5568,Z1926,Z1926⟩,⟨Z2689,Z6719,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),Z3839,Z7479,(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),(R (R Z5101 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2039,Z5747,Z2039,Z2039⟩,⟨(R u53 Z2819 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4216 u106 106),Z7755,(R u15 Z512 15)⟩,⟨(R Z1473 u61 61),Z5226,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u111 Z2228 111),Z6002,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7005,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4408,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1726,(R (R Z5454 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2472,Z6330,Z2472,Z2472⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3710,Z7363,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z4672,Z1082,Z1082⟩,⟨Z1957,(R Z5663 u106 106),Z1957,Z1957⟩,⟨Z2713,Z6754,Z2713,Z2713⟩⟩,⟨⟨Z317,Z3878,Z7576,Z317⟩,⟨(R u90 Z1319 90),(R Z5135 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2070,(R Z5778 u106 106),Z2070,Z2070⟩,⟨Z2869,Z6908,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z564 4),(R Z4316 u91 91),Z7799,(R u4 Z564 4)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5264,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2266,Z6106,Z2266,Z2266⟩,⟨(R u121 Z3036 121),Z7042,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4493,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1779,(R Z5477 u91 91),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,Z7405,(R u4 Z152 4)⟩,⟨Z1151,Z4700,Z1151,Z1151⟩,⟨Z1975,Z5692,Z1975,Z1975⟩,⟨(R u117 Z2737 117),Z6789,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4124 u86 86),Z7641,(R u4 Z352 4)⟩,⟨Z1343,(R Z5159 u86 86),Z1343,Z1343⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5810,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2909 u128 128),Z6928,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4349 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1588 96),Z5294,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6186,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3101 u128 128),Z7072,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z930,Z4541,Z930,Z930⟩,⟨(R u4 Z1827 4),(R Z5505 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6538,Z2609,Z2609⟩,⟨Z3545,Z7243,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3794,Z7449,(R u68 Z169 68)⟩,⟨Z1176,(R Z5064 u86 86),Z1176,Z1176⟩,⟨(R u111 Z2011 111),(R Z5714 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2759 53),Z6835,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4170 u86 86),Z7701,(R u65 Z418 65)⟩,⟨(R Z1419 u32 32),(R Z5189 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2191,Z5863,Z2191,Z2191⟩,⟨(R u121 Z2934 121),Z6973,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4376,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5422 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6258,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u111 Z3254 111),(R (R Z7127 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4570 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5541,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R (R Z6650 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3593,Z7279,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z7327,(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z4610,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2694,(R (R Z6730 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u14 Z248 14),Z3858,(R (R Z7488 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R Z1231 u86 86),(R Z5106 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2050,(R Z5755 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2833 117),Z6888,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4228,(R (R Z7765 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1481,Z5232,Z1481,Z1481⟩,⟨Z2239,Z6022,Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z7014,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4417,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1736,(R Z5460 u91 91),Z1736,Z1736⟩,⟨(R (R Z2478 u47 47) u64 64),Z6350,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3418,Z7180,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,Z7368,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z4678,Z1093,Z1093⟩,⟨Z1963,(R Z5668 u106 106),Z1963,Z1963⟩,⟨Z2717,(R (R Z6763 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z330,Z3882,Z7588,Z330⟩,⟨(R u90 Z1326 90),(R Z5141 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2076,(R Z5783 u106 106),Z2076,Z2076⟩,⟨(R Z2883 u64 64),Z6912,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4325 u91 91),(R (R Z7814 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1564,(R Z5270 u106 106),Z1564,Z1564⟩,⟨Z2276,Z6126,Z2276,Z2276⟩,⟨Z3052,Z7049,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z845 65),Z4504,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5489 u91 91),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7202,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,Z7419,(R u4 Z157 4)⟩,⟨Z1156,Z4710,Z1156,Z1156⟩,⟨Z1984,Z5697,Z1984,Z1984⟩,⟨(R u117 Z2742 117),Z6806,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4134 u86 86),(R (R Z7659 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1349,(R Z5172 u86 86),Z1349,Z1349⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨(R u57 Z2916 57),Z6936,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4355 u91 91),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1634 96),Z5299,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2348,Z6206,Z2348,Z2348⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7078,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z942,Z4551,Z942,Z942⟩,⟨(R u4 Z1834 4),Z5523,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6554,Z2623,Z2623⟩,⟨Z3550,Z7252,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,Z7457,(R u68 Z173 68)⟩,⟨Z1180,(R Z5070 u86 86),Z1180,Z1180⟩,⟨(R u111 Z2018 111),Z5722,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2763 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4185 u86 86),(R (R Z7722 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5211 u91 91),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2213,Z5954,Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4384 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u1 Z1663 1),(R Z5427 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2432 111),Z6278,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z987 4),(R Z4577 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1883 53),(R Z5546 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2668,(R (R Z6670 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3613,(R (R Z7292 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7298,(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4586 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5553,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2674,Z6694,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R (R Z7467 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1192,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1192,Z1192⟩,⟨Z2030,Z5735,Z2030,Z2030⟩,⟨Z2806,(R (R Z6862 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z440,Z4197,Z7736,Z440⟩,⟨Z1447,(R Z5217 u91 91),Z1447,Z1447⟩,⟨(R u111 Z2220 111),Z5970,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6993,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u14 Z678 14),Z4394,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u65 Z1694 65),(R Z5445 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6302,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3341,(R (R Z7157 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7344,(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z4653,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,Z5583,Z1947,Z1947⟩,⟨Z2703,Z6737,Z2703,Z2703⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3866,(R (R Z7530 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5112 u86 86),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2057,(R Z5769 u106 106),Z2057,Z2057⟩,⟨(R u117 Z2844 117),Z6897,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4240,(R (R Z7786 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1496 u125 125),Z5251,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2248,Z6038,Z2248,Z2248⟩,⟨(R u57 Z3012 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4472,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1762 u106 106),(R (R Z5467 u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u111 Z2487 111),(R (R Z6398 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3430,(R (R Z7187 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,Z4689,Z1129,Z1129⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨(R u53 Z2725 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3914 u91 91),Z7613,(R u4 Z339 4)⟩,⟨(R u90 Z1331 90),(R (R Z5148 u86 86) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2082,Z5798,Z2082,Z2082⟩,⟨Z2897,Z6920,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4332 u91 91) u106 106),(R (R Z7832 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u15 Z1569 15),Z5278,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2290 u106 106),Z6154,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3076,Z7059,Z3076,Z3076⟩⟩,⟨⟨(R Z885 u26 26),(R Z4516 u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1814,(R Z5495 u91 91),Z1814,Z1814⟩,⟨Z2582,Z6474,Z2582,Z2582⟩,⟨Z3534,Z7225,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3783,(R (R Z7433 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1163,Z4725,Z1163,Z1163⟩,⟨(R Z2003 u47 47),Z5704,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2751 117),Z6820,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4152 u86 86) u106 106),(R (R Z7672 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1364,(R Z5178 u86 86),Z1364,Z1364⟩,⟨Z2157,Z5846,Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z6942,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4365 u91 91),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u14 Z2363 14),(R (R Z6230 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7098,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4562 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),Z5531,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,(R (R Z6598 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3581,Z7261,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7302,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4597,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5558,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2679,Z6713,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),Z3833,Z7474,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R (R Z5097 u86 86) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2034,Z5743,Z2034,Z2034⟩,⟨(R u53 Z2810 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,Z4209,(R (R Z7747 u64 64) u128 128),Z493⟩,⟨(R Z1470 u61 61),Z5223,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2224,Z5989,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z7000 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u15 Z710 15),Z4400,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1712,(R Z5450 u91 91),Z1712,Z1712⟩,⟨Z2465,Z6318,Z2465,Z2465⟩,⟨Z3355,(R (R Z7169 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3697,Z7358,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z4662,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1952,Z5657,Z1952,Z1952⟩,⟨Z2707,(R (R Z6747 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u15 Z295 15),Z3875,(R (R Z7563 u64 64) u128 128),(R u15 Z295 15)⟩,⟨(R u121 Z1280 121),(R Z5131 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2066,(R Z5774 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2848 117),Z6905,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4250,(R (R Z7796 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1500,(R Z5258 u106 106),Z1500,Z1500⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨(R u121 Z3026 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4480,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R Z5474 u91 91),Z1770,Z1770⟩,⟨Z2495,Z6414,Z2495,Z2495⟩,⟨Z3463,Z7193,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3730,Z7399,(R u4 Z149 4)⟩,⟨Z1137,Z4694,Z1137,Z1137⟩,⟨Z1972,Z5687,Z1972,Z1972⟩,⟨(R u53 Z2732 53),Z6784,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,(R (R Z7629 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u90 Z1338 90),(R (R Z5154 u86 86) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5803,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2906 u128 128),Z6925,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z599,(R Z4344 u91 91),(R (R Z7845 u64 64) u128 128),Z599⟩,⟨(R u15 Z1573 15),Z5284,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2294 u106 106),Z6170,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3098,(R (R Z7067 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z913 u86 86),Z4532,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1818,(R Z5500 u91 91),Z1818,Z1818⟩,⟨Z2602,Z6498,Z2602,Z2602⟩,⟨Z3540,Z7234,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,Z7440,(R u68 Z166 68)⟩,⟨Z1169,(R Z5059 u86 86),Z1169,Z1169⟩,⟨(R u111 Z2008 111),(R Z5711 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6829,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4166 u86 86),(R (R Z7687 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1404,(R Z5183 u86 86),Z1404,Z1404⟩,⟨Z2161,Z5856,Z2161,Z2161⟩,⟨(R u121 Z2930 121),Z6964,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4373,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1653 96),(R Z5419 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6250,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7119,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4567 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z5537,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6634,Z2660,Z2660⟩,⟨Z3586,Z7273,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7320,(R u65 Z24 65)⟩,⟨Z1018,Z4605,Z1018,Z1018⟩,⟨Z1929,Z5569,Z1929,Z1929⟩,⟨Z2690,Z6721,Z2690,Z2690⟩⟩,⟨⟨Z225,Z3840,Z7481,Z225⟩,⟨(R u96 Z1217 96),(R Z5103 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2044,Z5749,Z2044,Z2044⟩,⟨(R u53 Z2820 53),Z6884,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,Z4217,(R (R Z7758 u64 64) u128 128),Z517⟩,⟨Z1475,Z5228,Z1475,Z1475⟩,⟨(R u111 Z2232 111),Z6006,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R Z7008 u64 64) u128 128),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4409,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1729,(R Z5455 u91 91),Z1729,Z1729⟩,⟨(R (R Z2475 u47 47) u64 64),Z6334,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3375,Z7177,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3712,Z7364,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z4673,Z1087,Z1087⟩,⟨Z1959,(R Z5665 u106 106),Z1959,Z1959⟩,⟨Z2714,Z6755,Z2714,Z2714⟩⟩,⟨⟨Z323,Z3879,(R (R Z7577 u64 64) u128 128),Z323⟩,⟨(R u90 Z1320 90),(R Z5137 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2071,(R Z5779 u106 106),Z2071,Z2071⟩,⟨Z2878,Z6909,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),(R Z4321 u91 91),Z7804,(R u4 Z566 4)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5265,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2267,Z6110,Z2267,Z2267⟩,⟨(R u121 Z3037 121),Z7043,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4496,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1782,(R Z5478 u91 91),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6434,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,Z7197,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,Z7406,(R u4 Z153 4)⟩,⟨Z1153,Z4705,Z1153,Z1153⟩,⟨Z1976,Z5693,Z1976,Z1976⟩,⟨(R u117 Z2738 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4129 u86 86) u91 91),(R (R Z7642 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1344,(R Z5160 u86 86),Z1344,Z1344⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5811,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2910 u128 128),(R (R Z6931 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4350 u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1594,Z5295,Z1594,Z1594⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6190,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3102,Z7073,Z3102,Z3102⟩⟩,⟨⟨Z935,Z4542,Z935,Z935⟩,⟨(R u4 Z1828 4),(R Z5507 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6542,Z2610,Z2610⟩,⟨Z3546,(R (R Z7247 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3797,(R (R Z7452 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1177,(R Z5066 u86 86),Z1177,Z1177⟩,⟨(R u111 Z2012 111),(R Z5716 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2760 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4174 u86 86),(R (R Z7704 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5191 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u121 Z2936 121),Z6975,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z667 14),Z4378,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5424 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6266,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R u111 Z3256 111),Z7128,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4572 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z5542 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩,⟨Z3594,(R (R Z7282 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R (R Z7331 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),Z4617,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1939,Z5574,Z1939,Z1939⟩,⟨Z2697,Z6732,Z2697,Z2697⟩⟩,⟨⟨Z251,Z3859,Z7490,Z251⟩,⟨Z1235,(R Z5108 u86 86),Z1235,Z1235⟩,⟨Z2052,(R Z5757 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z6889,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4230,(R (R Z7768 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1484,Z5234,Z1484,Z1484⟩,⟨Z2242,(R (R Z6025 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z3002 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4418,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1744,(R Z5461 u91 91),Z1744,Z1744⟩,⟨(R u111 Z2481 111),Z6362,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3420,Z7181,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R (R Z7369 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z4679,Z1098,Z1098⟩,⟨Z1964,(R Z5669 u106 106),Z1964,Z1964⟩,⟨Z2718,Z6764,Z2718,Z2718⟩⟩,⟨⟨(R Z332 u79 79),Z3883,Z7593,(R Z332 u79 79)⟩,⟨(R u90 Z1327 90),(R Z5142 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2077,(R Z5785 u106 106),Z2077,Z2077⟩,⟨(R Z2885 u64 64),Z6913,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4326 u91 91),(R (R Z7822 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u15 Z1565 15),(R Z5271 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2278,Z6130,Z2278,Z2278⟩,⟨Z3072,(R (R Z7052 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z849 65),Z4509,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z5490 u91 91),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6454,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z7215,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R (R Z7422 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1157,Z4712,Z1157,Z1157⟩,⟨Z1990,Z5698,Z1990,Z1990⟩,⟨(R u117 Z2744 117),Z6808,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4135 u86 86),Z7660,(R u68 Z367 68)⟩,⟨Z1352,(R Z5173 u86 86),Z1352,Z1352⟩,⟨Z2147,Z5839,Z2147,Z2147⟩,⟨(R u57 Z2917 57),Z6937,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4356 u91 91),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1635 96),Z5300,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2359,Z6210,Z2359,Z2359⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7081 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z944,Z4552,Z944,Z944⟩,⟨(R u4 Z1836 4),Z5525,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z6562,Z2634,Z2634⟩,⟨Z3574,Z7253,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R (R Z7460 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1181,(R Z5072 u86 86),Z1181,Z1181⟩,⟨(R u111 Z2020 111),Z5724,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2780 117),Z6850,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4186 u86 86),(R (R Z7726 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u90 Z1435 90),(R (R Z5212 u91 91) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2214 u47 47),Z5957,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2943 121),Z6982,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4385,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u1 Z1666 1),(R Z5428 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2433 111),Z6286,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3325,Z7140,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z989 4),(R Z4578 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1887 53),(R Z5547 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2670,Z6674,Z2670,Z2670⟩,⟨Z3620,Z7293,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36321 ok36321)
