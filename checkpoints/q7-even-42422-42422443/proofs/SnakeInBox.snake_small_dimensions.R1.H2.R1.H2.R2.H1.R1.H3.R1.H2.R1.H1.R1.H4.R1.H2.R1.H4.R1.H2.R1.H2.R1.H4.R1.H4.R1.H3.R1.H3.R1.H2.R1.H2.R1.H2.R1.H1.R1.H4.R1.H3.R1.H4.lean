import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s18043 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117656066375756) (lf 155659) (lf 155659)) (node (lf 7583703085) (lf 1153024868632461332) (lf 7583703085) (lf 7583703085)) (lf 1859779) (lf 3375445)) (node (node (lf 9887797105876965343236) (lf 1080989263216902244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416622761) (lf 1153030366995988512) (lf 12416622761) (lf 12416622761)) (lf 1958059) (lf 1035922481355735084)) (node (node (lf 12550627467) (lf 1022407286104293408) (lf 12550627467) (lf 12550627467)) (node (lf 109964384813188) (lf 1153049061915164752) (lf 109964384813188) (lf 109964384813188)) (lf 2056437) (lf 1144039658604183652)) (node (node (lf 3825541159) (lf 124809469542470) (lf 3825541159) (lf 3825541159)) (lf 117661905731730) (lf 9408965512754617893054) (lf 98964100186164))) (node (node (node (lf 7158066364012550996100) (lf 131949717749836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550840499) (lf 1153024868766679062) (lf 12550840499) (lf 12550840499)) (lf 57731273252903) (lf 3424613)) (node (node (lf 9731956877) (lf 1022398488668962828) (lf 9731956877) (lf 9731956877)) (node (lf 4094124085) (lf 1153049058962374692) (lf 4094124085) (lf 4094124085)) (lf 7315497005) (lf 102263641718842)) (node (node (lf 12684796045) (lf 1022418281489170468) (lf 12684796045) (lf 12684796045)) (lf 4899528773) (lf 8389566565) (lf 9060712568)) (node (node (lf 3959791659) (lf 1152999579327774732) (lf 3959791659) (lf 3959791659)) (lf 119311441649815) (lf 3260685) (lf 8855473082258443518004))) (node (node (node (lf 1368199) (lf 1144040757645852750) (lf 1368199) (lf 1368199)) (node (lf 101716973625493) (lf 1153022670011826202) (lf 101716973625493) (lf 101716973625493)) (lf 66527500738633) (lf 3391859)) (node (node (lf 1220629) (lf 1022398488803180558) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 999917876343930928) (lf 516155) (lf 516155)) (lf 1974385) (lf 125353251864654)) (node (node (lf 270361) (lf 138003608895536) (lf 270361) (lf 270361)) (lf 14564335817) (lf 17114783959) (lf 963864884029259820)) (node (node (lf 33538124849165) (lf 999883789201260558) (lf 33538124849165) (lf 33538124849165)) (lf 12691900403601495359512) (lf 3457325) (lf 1144016568389828666))) (node (node (node (lf 1384601) (lf 1144031961553010774) (lf 1384601) (lf 1384601)) (node (lf 16577405079) (lf 1153018272367902752) (lf 16577405079) (lf 16577405079)) (lf 893027) (lf 3506557)) (node (node (lf 5972959257) (lf 1022421578950361108) (lf 5972959257) (lf 5972959257)) (node (lf 4094042145) (lf 1153035866433257532) (lf 4094042145) (lf 4094042145)) (lf 9445818464107210014928) (lf 9060679770)) (node (node (lf 88255274414894044026257412) (lf 1022435875286089788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1712209) (lf 2056379) (lf 9371972904725949218860)) (node (node (lf 11879669903) (lf 1153030365788028942) (lf 11879669903) (lf 11879669903)) (lf 17248805073) (lf 3375425) (lf 9371981919621785370682)))) (node (node (node (node (lf 1138821) (lf 8053801036) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 6936669408524805292054) (lf 16174686381) (lf 16174686381)) (lf 57731139018789) (lf 3211609)) (node (node (lf 774698310208405636) (lf 1144039658134405220) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638576115739) (lf 1044957170078908448) (lf 34638576115739) (lf 34638576115739)) (lf 1663147) (lf 94567060701228)) (node (node (lf 1319067) (lf 1022420480244023328) (lf 1319067) (lf 1319067)) (lf 1630279) (lf 2023651) (lf 126452763656294)) (node (node (lf 7046766629) (lf 1022435876628267088) (lf 7046766629) (lf 7046766629)) (lf 5973254165) (lf 3416479) (lf 98964368638004))) (node (node (node (lf 565253) (lf 139646433460300) (lf 565253) (lf 565253)) (node (lf 29140480991253) (lf 1153030366324899862) (lf 29140480991253) (lf 29140480991253)) (lf 128108608413863) (lf 3457383)) (node (node (lf 14026940557) (lf 1022407284762116108) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 1153025969352065062) (lf 68723570860085) (lf 68723570860085)) (lf 7584211047) (lf 1144016568389681159)) (node (node (lf 846764701211852940) (lf 140752723410980) (lf 846764701211852940) (lf 846764701211852940)) (lf 5436416069) (lf 7852564533) (lf 139646433460231)) (node (node (lf 12550774955) (lf 1153009474932572172) (lf 12550774955) (lf 12550774955)) (lf 135804653068439) (lf 3293461) (lf 1080962874937835572))) (node (node (node (lf 79791760605869320014184452) (lf 139646433427534) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 134702859460757) (lf 999903581216161818) (lf 134702859460757) (lf 134702859460757)) (lf 132506789404901) (lf 3375481)) (node (node (lf 810731505810817156) (lf 1022408384407977998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564859) (lf 7010609525898806263864) (lf 1564859) (lf 1564859)) (lf 13577312605488510795824) (lf 8926462030)) (node (node (lf 1335331) (lf 140749300523056) (lf 1335331) (lf 1335331)) (lf 5302231115) (lf 2023639) (lf 1144008871808434220)) (node (node (lf 97318390292645) (lf 1153009475066789902) (lf 97318390292645) (lf 97318390292645)) (lf 1558312547387064394) (lf 3277107) (lf 102262903521338))) (node (node (node (lf 1006739467) (lf 1144039658134208602) (lf 1006739467) (lf 1006739467)) (node (lf 16577257623) (lf 1153022670414479392) (lf 16577257623) (lf 16577257623)) (lf 909387) (lf 3408255)) (node (node (lf 12416393367) (lf 1022405086409916438) (lf 12416393367) (lf 12416393367)) (node (lf 1441185969645944864) (lf 1153029269497610302) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 9445818464106941382832) (lf 9060712538)) (node (node (lf 125906229502117) (lf 140752723607612) (lf 125906229502117) (lf 125906229502117)) (lf 101553901283135817486237712) (lf 1711436586065690684) (lf 1144008871808827436)) (node (node (lf 12819243151) (lf 1044957168870948878) (lf 12819243151) (lf 12819243151)) (lf 1777825) (lf 3178821) (lf 102262903865402)))) (node (node (node (node (lf 1335431) (lf 1080989262411497548) (lf 1335431) (lf 1335431)) (node (lf 132503030833297) (lf 999887088273063958) (lf 132503030833297) (lf 132503030833297)) (lf 134705812644037) (lf 3440987)) (node (node (lf 1140973581) (lf 126452159676518) (lf 1140973581) (lf 1140973581)) (node (lf 94905178115550791936065562) (lf 1153018272636338212) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8389533805) (lf 837768495663366196)) (node (node (lf 1269901) (lf 1022431475360464928) (lf 1269901) (lf 1269901)) (lf 98531217785703672605851654) (lf 1859795) (lf 1144040757645852677)) (node (node (lf 15637749927) (lf 124809469689944) (lf 15637749927) (lf 15637749927)) (lf 1531287650483863572) (lf 3178761) (lf 98964100300852))) (node (node (node (lf 1613957) (lf 126450683035726) (lf 1613957) (lf 1613957)) (node (lf 33538661720085) (lf 140752387751958) (lf 33538661720085) (lf 33538661720085)) (lf 9076870067985174806694) (lf 3457387)) (node (node (lf 1812111379) (lf 1022421578413490188) (lf 1812111379) (lf 1812111379)) (node (lf 8389107757) (lf 7010591507102250238000) (lf 8389107757) (lf 8389107757)) (lf 7449927759) (lf 126452897726540)) (node (node (lf 2214780943) (lf 1022435873809694758) (lf 2214780943) (lf 2214780943)) (lf 7047094345) (lf 2023543) (lf 810742496966901804)) (node (node (lf 12550758563) (lf 1153025967607234572) (lf 12550758563) (lf 12550758563)) (lf 9076798002144061571222) (lf 3178789) (lf 102259816497210))) (node (node (node (lf 1646727) (lf 1080981565830021206) (lf 1646727) (lf 1646727)) (node (lf 9002839869819446395028) (lf 140752387784730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 132506789388457) (lf 3473785)) (node (node (lf 963853893275631750) (lf 1022431474152505358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228358201) (lf 1153025970560024632) (lf 4228358201) (lf 4228358201)) (lf 132507191877809) (lf 139647037456462)) (node (node (lf 11476967587) (lf 1022435875017654328) (lf 11476967587) (lf 11476967587)) (lf 44535388921869) (lf 13872496543863466164280) (lf 963864886579478572)) (node (node (lf 103915460010125) (lf 999900281875922958) (lf 103915460010125) (lf 103915460010125)) (lf 12765696388194831515674) (lf 3277113) (lf 1035930175722438714))) (node (node (node (lf 10403029131) (lf 131949449314394) (lf 10403029131) (lf 10403029131)) (node (lf 1107986675349635222) (lf 7231979448788838760480) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 109412288176133264657432618) (lf 3539327)) (node (node (lf 12416458905) (lf 138003608682518) (lf 12416458905) (lf 12416458905)) (node (lf 14161584323) (lf 1153049060707205182) (lf 14161584323) (lf 14161584323)) (lf 958515) (lf 139647037456474)) (node (node (lf 8412526040113556504708) (lf 1022435875420307518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16174948497) (lf 1720444884832141422) (lf 837768492777685044)) (node (node (lf 12819161231) (lf 999881590580625428) (lf 12819161231) (lf 12819161231)) (lf 17248755921) (lf 3375437) (lf 6040436812)))) (node (node (node (node (lf 1597579) (lf 1080990361923141708) (lf 1597579) (lf 1597579)) (node (lf 3959840803) (lf 999900282412793878) (lf 3959840803) (lf 3959840803)) (lf 9003074085041039229092) (lf 3318163)) (node (node (lf 3288473613) (lf 1144046255204139120) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150620029082) (lf 1153025969217847332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315693645) (lf 1080962875541815348)) (node (node (lf 1319061) (lf 1044959918857977888) (lf 1319061) (lf 1319061)) (lf 8486466154191170060422) (lf 8389599349) (lf 131950456045680)) (node (node (lf 12416589993) (lf 17181728990) (lf 12416589993) (lf 12416589993)) (lf 12618104419557713788950) (lf 3293449) (lf 8855464075059188760628))) (node (node (node (lf 319495) (lf 139646433181774) (lf 319495) (lf 319495)) (node (lf 101716973740181) (lf 999889287564787738) (lf 101716973740181) (lf 101716973740181)) (lf 66528037642343) (lf 3441009)) (node (node (lf 10134659219) (lf 1022435872064864268) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 1153025970023153712) (lf 12685107373) (lf 12685107373)) (lf 1974511) (lf 8926494796)) (node (node (lf 4228079639) (lf 1022418282294476848) (lf 4228079639) (lf 4228079639)) (lf 15638012103) (lf 8523800679) (lf 8412553061706957799468)) (node (node (lf 33538124898317) (lf 6936651389728249266190) (lf 33538124898317) (lf 33538124898317)) (lf 1777753) (lf 3309861) (lf 1035930175722324026))) (node (node (node (lf 1646725) (lf 1035945570361720918) (lf 1646725) (lf 1646725)) (node (lf 12819308711) (lf 6789194540624220913696) (lf 12819308711) (lf 12819308711)) (lf 1049465172316979368) (lf 3391869)) (node (node (lf 2214797333) (lf 1022407285298987028) (lf 2214797333) (lf 2214797333)) (node (lf 4228325409) (lf 999903583497863228) (lf 4228325409) (lf 4228325409)) (lf 132507057660081) (lf 117656804851798)) (node (node (lf 55528894341157) (lf 140752723574840) (lf 55528894341157) (lf 55528894341157)) (lf 44535523139599) (lf 1040507) (lf 1144008871808548908)) (node (node (lf 8707709976289488486540) (lf 999903580410855438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1827025) (lf 3473723) (lf 1026922977675739194))) (node (node (node (lf 13624369291) (lf 139646433427546) (lf 13624369291) (lf 13624369291)) (node (lf 8120639541) (lf 999903581618815008) (lf 8120639541) (lf 8120639541)) (lf 1941707) (lf 94567060324396)) (node (node (lf 3959644179) (lf 1022420479841370138) (lf 3959644179) (lf 3959644179)) (node (lf 5167980613) (lf 140752388145222) (lf 5167980613) (lf 5167980613)) (lf 811059) (lf 1080989263955099748)) (node (node (lf 1384615) (lf 124809469526084) (lf 1384615) (lf 1384615)) (lf 745555) (lf 140204310257855) (lf 837768495059386420)) (node (node (lf 1071961176328683662) (lf 1153009475469443092) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 827491) (lf 3457359) (lf 1026938369496236108))))) (node (node (node (node (node (lf 286731) (lf 1144031961552699468) (lf 286731) (lf 286731)) (node (lf 11216124826914660876304) (lf 999903580813508628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1859747) (lf 3424597)) (node (node (lf 9887797121270329483268) (lf 9372026978707803340900) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416622745) (lf 999913477223612448) (lf 12416622745) (lf 12416622745)) (lf 1859787) (lf 1080958477495304236)) (node (node (lf 102264984453258) (lf 1022408385615937568) (lf 102264984453258) (lf 102264984453258)) (lf 1026930679425286276) (lf 2007267) (lf 1144039658738401380)) (node (node (lf 7046766631) (lf 1044959921408114758) (lf 7046766631) (lf 7046766631)) (lf 5973368901) (lf 17249067249) (lf 98964368621620))) (node (node (node (lf 106501) (lf 1144046255204073548) (lf 106501) (lf 106501)) (node (lf 1532083) (lf 999903580947726358) (lf 1532083) (lf 1532083)) (lf 108203214782563847118798918) (lf 3457381)) (node (node (lf 11879456911) (lf 1022399588180606988) (lf 11879456911) (lf 11879456911)) (node (lf 4094124077) (lf 1153018272770555942) (lf 4094124077) (lf 4094124077)) (lf 16175177957) (lf 1080966174210916410)) (node (node (lf 1220749) (lf 1022420480512458788) (lf 1220749) (lf 1220749)) (lf 5436416071) (lf 1024117) (lf 139646903238776)) (node (node (lf 3959775267) (lf 6051198665889813790732) (lf 3959775267) (lf 3959775267)) (lf 122609976631447) (lf 3326221) (lf 1035926878395613236))) (node (node (node (lf 1630343) (lf 131949449314382) (lf 1630343) (lf 1630343)) (node (lf 134702591025301) (lf 7231970438291049119770) (lf 134702591025301) (lf 134702591025301)) (lf 66527500738601) (lf 3424627)) (node (node (lf 10182836929063844724740) (lf 1022399588314824718) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341883) (lf 1153040263674527792) (lf 8523341883) (lf 8523341883)) (lf 62129454063665) (lf 126452763508814)) (node (node (lf 270353) (lf 1044959919931719728) (lf 270353) (lf 270353)) (lf 15638077641) (lf 2089207) (lf 94564040409132)) (node (node (lf 90673421238059478307651620) (lf 1153006176531857422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564384969) (lf 3522861) (lf 102260621819962))) (node (node (node (lf 1646745) (lf 1035953265466703962) (lf 1646745) (lf 1646745)) (node (lf 12819259543) (lf 6936804522011184791584) (lf 12819259543) (lf 12819259543)) (lf 893003) (lf 3539325)) (node (node (lf 5973155865) (lf 1022435872601735188) (lf 5973155865) (lf 5973155865)) (node (lf 3825606689) (lf 1153040264479834172) (lf 3825606689) (lf 3825606689)) (lf 9445818464107210014896) (lf 8322236421)) (node (node (lf 88255274414894044227608580) (lf 124809469460540) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 62127843434573) (lf 1711436586065756268) (lf 1035922480617537580)) (node (node (lf 12819243175) (lf 1153035863346249742) (lf 12819243175) (lf 12819243175)) (lf 14966988961) (lf 3408193) (lf 1080966173204283450)))) (node (node (node (node (lf 1204357) (lf 8322236492) (lf 1204357) (lf 1204357)) (node (lf 16174686377) (lf 999883789738131478) (lf 16174686377) (lf 16174686377)) (lf 107598678076773038304280644) (lf 3277145)) (node (node (lf 1171471) (lf 1080990362460094566) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665770) (lf 140752387833888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9224444023323630321834) (lf 1144008871808172037)) (node (node (lf 10403094669) (lf 1022421579755667488) (lf 10403094669) (lf 10403094669)) (lf 56630151028807) (lf 2023635) (lf 126452897874022)) (node (node (lf 3825606697) (lf 124809469624400) (lf 3825606697) (lf 3825606697)) (lf 1531287650886631492) (lf 3514795) (lf 1144013269854961716))) (node (node (node (lf 1155205) (lf 1026938369496236110) (lf 1155205) (lf 1155205)) (node (lf 33538930286629) (lf 999913476552523798) (lf 33538930286629) (lf 33538930286629)) (lf 9076870068535266394310) (lf 3260777)) (node (node (lf 11879587985) (lf 1022408384273760268) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860077) (lf 1153035864956862502) (lf 68723570860077) (lf 68723570860077)) (lf 8523751535) (lf 117656804573260)) (node (node (lf 2214813719) (lf 1022418281623388198) (lf 2214813719) (lf 2214813719)) (lf 5973286981) (lf 958517) (lf 139647037456508)) (node (node (lf 11611234443) (lf 1153011673955860492) (lf 11611234443) (lf 11611234443)) (lf 135804116066455) (lf 3162391) (lf 98964368982068))) (node (node (node (lf 1187975) (lf 139646433460302) (lf 1187975) (lf 1187975)) (node (lf 134702322458773) (lf 1153025968546758682) (lf 134702322458773) (lf 134702322458773)) (lf 132506789404873) (lf 3408249)) (node (node (lf 10256777027746147745798) (lf 1022413881966198798) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 999902483717783608) (lf 17114325179) (lf 17114325179)) (lf 141303419363561) (lf 9060679758)) (node (node (lf 2617548835) (lf 140754334122032) (lf 2617548835) (lf 2617548835)) (lf 6107537483) (lf 66528440295513) (lf 94564040425516)) (node (node (lf 103915728511141) (lf 1153011674090078222) (lf 103915728511141) (lf 103915728511141)) (lf 1558312547387064346) (lf 3424565) (lf 1144016568389845050))) (node (node (node (lf 1812045835) (lf 126451891093594) (lf 1812045835) (lf 1812045835)) (node (lf 855785096216887446) (lf 7010609512704666730528) (lf 855785096216887446) (lf 855785096216887446)) (lf 909355) (lf 3441023)) (node (node (lf 14563877015) (lf 1022408384944848918) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 1153030369009254462) (lf 4765294659) (lf 4765294659)) (lf 9445818463007429755056) (lf 139646433181701)) (node (node (lf 6641602578041397330052) (lf 140754334220348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12396716465226540187664) (lf 14020088513050675347516) (lf 837768491838160948)) (node (node (lf 16040583345) (lf 140752387686414) (lf 16040583345) (lf 16040583345)) (lf 2105553) (lf 3260741) (lf 1144016568390189114)))) (node (node (node (node (lf 1597575) (lf 125352379449420) (lf 1597575) (lf 1597575)) (node (lf 1080961228892078224) (lf 1153009475603660822) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 128108474179749) (lf 3473755)) (node (node (lf 2214731791) (lf 1144040757646000230) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124557991190806554) (lf 1153022670682914852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7584194637) (lf 98965106933812)) (node (node (lf 1548443) (lf 1022435873407041568) (lf 1548443) (lf 1548443)) (lf 127008023060679) (lf 1859763) (lf 1144040758115811430)) (node (node (lf 11879653541) (lf 1044959922616074328) (lf 11879653541) (lf 11879653541)) (lf 1761367) (lf 3211529) (lf 98964368736308))) (node (node (node (lf 1105927) (lf 131948912263246) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 6936696432321592819738) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1908841) (lf 3285391)) (node (node (lf 3422724115) (lf 1022424876948422668) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810925) (lf 1153022671488221232) (lf 68723570810925) (lf 68723570810925)) (lf 8523735119) (lf 131950321729612)) (node (node (lf 4228128791) (lf 1044959919260631078) (lf 4228128791) (lf 4228128791)) (lf 13490512069) (lf 8523817079) (lf 8412526040109193527340)) (node (node (lf 12550758539) (lf 1153035863212032012) (lf 12550758539) (lf 12550758539)) (lf 9076770979996205891734) (lf 3195173) (lf 963872580610654266))) (node (node (node (lf 1187973) (lf 117655797973078) (lf 1187973) (lf 1187973)) (node (lf 9002857884217955877012) (lf 7231862355198526914592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1080992019110461640) (lf 3187075)) (node (node (lf 1677910037) (lf 140752723230734) (lf 1677910037) (lf 1677910037)) (node (lf 4228358193) (lf 1153029269094957112) (lf 4228358193) (lf 4228358193)) (lf 141303419347177) (lf 117656804606038)) (node (node (lf 12013838499) (lf 138003608961080) (lf 12013838499) (lf 12013838499)) (lf 44535388872717) (lf 13872496543863466033208) (lf 1026915279752085548)) (node (node (lf 6936768500368374268044) (lf 1153022669206519822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 17114587351) (lf 3359035) (lf 102262635184186))) (node (node (node (lf 13624254603) (lf 131949717749850) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287171734) (lf 7305766425083811184672) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1958125) (lf 810742499852582956)) (node (node (lf 14564139161) (lf 1044959918186889238) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 1153035866970128452) (lf 14161600707) (lf 14161600707)) (lf 974947) (lf 1035953267547095140)) (node (node (lf 8412526040113757855876) (lf 124809469476926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 131955422724240) (lf 14093884496544902529086) (lf 8412553066105004310580)) (node (node (lf 1071961176731369638) (lf 999883789603913748) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 17248755873) (lf 3440973) (lf 8322138188)))) (node (node (node (node (lf 1335443) (lf 126451891093580) (lf 1335443) (lf 1335443)) (node (lf 3959840787) (lf 1153022669743390742) (lf 3959840787) (lf 3959840787)) (lf 8707908163813707907236) (lf 3514795)) (node (node (lf 5435957261) (lf 1144046255204171888) (lf 5435957261) (lf 5435957261)) (node (lf 9224218816401005428890) (lf 1153030367264423972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7315693613) (lf 98964099989511)) (node (node (lf 12684894349) (lf 140752723378208) (lf 12684894349) (lf 12684894349)) (lf 1035945575462789254) (lf 8121131109) (lf 1144046255808168048)) (node (node (lf 15637815465) (lf 17181925598) (lf 15637815465) (lf 15637815465)) (lf 119311441748119) (lf 3326217) (lf 1026919679140855860))) (node (node (node (lf 581639) (lf 1035953265466703950) (lf 581639) (lf 581639)) (node (lf 103916265447589) (lf 999895884634652698) (lf 103916265447589) (lf 103916265447589)) (lf 66527500755017) (lf 3457393)) (node (node (lf 10403111059) (lf 124809469067276) (lf 10403111059) (lf 10403111059)) (node (lf 12685058221) (lf 1153029268558086192) (lf 12685058221) (lf 12685058221)) (lf 17114718439) (lf 9060712524)) (node (node (lf 4228079631) (lf 1022420481317765168) (lf 4228079631) (lf 4228079631)) (lf 14027399365) (lf 8523800663) (lf 837764096744439852)) (node (node (lf 33538393350181) (lf 999881590177972238) (lf 33538393350181) (lf 33538393350181)) (lf 8120901719) (lf 3162407) (lf 1080966172667117626))) (node (node (node (lf 1253521) (lf 1080981566367072342) (lf 1253521) (lf 1253521)) (node (lf 12819308695) (lf 6936768493214165762080) (lf 12819308695) (lf 12819308695)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 3825410069) (lf 1022413882368851988) (lf 3825410069) (lf 3825410069)) (node (lf 4228259873) (lf 1153025970828460092) (lf 4228259873) (lf 4228259873)) (lf 141303419314353) (lf 117656804884566)) (node (node (lf 88253503491431971867082756) (lf 1022421581634715708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535523106831) (lf 1007707) (lf 8486529189186280128556)) (node (node (lf 8707709974640019669132) (lf 1153025967741452302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2105567) (lf 3506491) (lf 1026922977944174650))) (node (node (node (lf 7453250302387237781643) (lf 139646433460314) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639529) (lf 1153025968949411872) (lf 8120639529) (lf 8120639529)) (lf 1941675) (lf 1026915281966759980)) (node (node (lf 3959644171) (lf 1022435873004388378) (lf 3959644171) (lf 3959644171)) (node (lf 6778593349) (lf 999917878491414608) (lf 6778593349) (lf 6778593349)) (lf 679987) (lf 125352379449351)) (node (node (lf 1892519) (lf 140752723673156) (lf 1892519) (lf 1892519)) (lf 6107619411) (lf 9445881521099734106334) (lf 9371783757939645825076)) (node (node (lf 1450033) (lf 1153018271562596372) (lf 1450033) (lf 1450033)) (lf 843875) (lf 3211601) (lf 1035945568885194828))))) (node (node (node (node (node (lf 286739) (lf 125351037190220) (lf 286739) (lf 286739)) (node (lf 11879686313) (lf 1153025968144105492) (lf 11879686313) (lf 11879686313)) (lf 1876069) (lf 3490133)) (node (node (lf 11610988683) (lf 125352648048740) (lf 11610988683) (lf 11610988683)) (node (lf 101716906541208) (lf 1153035864554209312) (lf 101716906541208) (lf 101716906541208)) (lf 1859755) (lf 94566926450732)) (node (node (lf 10805797013) (lf 1022413883174158368) (lf 10805797013) (lf 10805797013)) (lf 125357547602052) (lf 2007251) (lf 1080990363332509798)) (node (node (lf 3288670245) (lf 140752723689542) (lf 3288670245) (lf 3288670245)) (lf 5973368853) (lf 17249059056) (lf 1144013269854945332))) (node (node (node (lf 172037) (lf 8322482252) (lf 172037) (lf 172037)) (node (lf 1466515) (lf 1153025968278323222) (lf 1466515) (lf 1466515)) (lf 108203214782563847118798886) (lf 3506533)) (node (node (lf 14026940559) (lf 1022401787203895308) (lf 14026940559) (lf 14026940559)) (node (lf 8389107771) (lf 1153022670817132582) (lf 8389107771) (lf 8389107771)) (lf 16175177901) (lf 1144016568389681157)) (node (node (lf 1548437) (lf 124809469263908) (lf 1548437) (lf 1548437)) (lf 5973286983) (lf 8389566517) (lf 139647037456504)) (node (node (lf 1417387) (lf 7010483400919983849484) (lf 1417387) (lf 1417387)) (lf 118211661586583) (lf 3195157) (lf 9371981916323250487348))) (node (node (node (lf 335889) (lf 1144046255204073550) (lf 335889) (lf 335889)) (node (lf 103915996881045) (lf 999902481704517658) (lf 103915996881045) (lf 103915996881045)) (lf 108807456308923179341512744) (lf 3539315)) (node (node (lf 12147925139) (lf 1022401787338113038) (lf 12147925139) (lf 12147925139)) (node (lf 1040447) (lf 140752387964976) (lf 1040447) (lf 1040447)) (lf 13577312605488510992464) (lf 126452897726542)) (node (node (lf 1319065) (lf 140749300326448) (lf 1319065) (lf 1319065)) (lf 15638143177) (lf 16577781975) (lf 1026915279751970860)) (node (node (lf 90673421238059478307651596) (lf 6936696425724523053070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14564384921) (lf 3244337) (lf 1035930175722340410))) (node (node (node (lf 1646761) (lf 125352379449434) (lf 1646761) (lf 1646761)) (node (lf 12013854871) (lf 7010591498306157215776) (lf 12013854871) (lf 12013854871)) (lf 892971) (lf 3359103)) (node (node (lf 10268893333) (lf 124809469132820) (lf 10268893333) (lf 10268893333)) (node (lf 1441185969646010416) (lf 140752388063292) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8892402629997261095088) (lf 8926494810)) (node (node (lf 125906229436579) (lf 138003608993852) (lf 125906229436579) (lf 125906229436579)) (lf 44535523155985) (lf 14020088513050675347516) (lf 94566322470956)) (node (node (lf 11879637135) (lf 999917874062229518) (lf 11879637135) (lf 11879637135)) (lf 1777873) (lf 3522881) (lf 1080966173472718906)))) (node (node (node (node (lf 1138823) (lf 139646433181772) (lf 1138823) (lf 1138823)) (node (lf 16174686353) (lf 1153006177068728342) (lf 16174686353) (lf 16174686353)) (lf 107598678076773038304280612) (lf 3359067)) (node (node (lf 79174434898054) (lf 1080990362728530022) (lf 79174434898054) (lf 79174434898054)) (node (lf 94905178124558541550665754) (lf 1153012775078117412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1941613) (lf 1144008871808172039)) (node (node (lf 12684845205) (lf 1130507970812559392) (lf 12684845205) (lf 12684845205)) (lf 56630151012419) (lf 2023603) (lf 126452763689062)) (node (node (lf 7046897705) (lf 1044959922079203408) (lf 7046897705) (lf 7046897705)) (lf 1531287650886631444) (lf 3547567) (lf 963869284625989684))) (node (node (node (lf 1220741) (lf 117656066375758) (lf 1220741) (lf 1220741)) (node (lf 33538930286613) (lf 1153035863883120662) (lf 33538930286613) (lf 33538930286613)) (lf 9076870068535266394278) (lf 3309929)) (node (node (lf 14027202705) (lf 1022413881831981068) (lf 14027202705) (lf 14027202705)) (node (lf 4094074925) (lf 140752387883046) (lf 4094074925) (lf 4094074925)) (lf 7584211023) (lf 9060433996)) (node (node (lf 2214813711) (lf 1022420480646676518) (lf 2214813711) (lf 2214813711)) (lf 7047028805) (lf 16443547829) (lf 6862999537914772619308)) (node (node (lf 1532075) (lf 1153018271025725452) (lf 1532075) (lf 1532075)) (lf 9076798002144061571270) (lf 3211543) (lf 1144013269855305780))) (node (node (node (lf 1253511) (lf 1026938369496268886) (lf 1253511) (lf 1253511)) (node (lf 9002857885867424759972) (lf 1153030366593335322) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 132506789404841) (lf 3424633)) (node (node (lf 14429659287) (lf 1022420479036063758) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 1153024871048380472) (lf 17114325179) (lf 17114325179)) (lf 132507192074417) (lf 8926494798)) (node (node (lf 3422855203) (lf 1022420481854636088) (lf 3422855203) (lf 3422855203)) (lf 6107553867) (lf 66527500640313) (lf 1144008871808450604)) (node (node (lf 97318390243469) (lf 1153012773601722382) (lf 97318390243469) (lf 97318390243469)) (lf 1558312547386998810) (lf 3473717) (lf 8486466146488078221370))) (node (node (node (lf 5033271307) (lf 126452159529050) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974287270054) (lf 999902482107170848) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 811051) (lf 3473791)) (node (node (lf 12416393365) (lf 1022420479572934678) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 1153035866567475262) (lf 13356277955) (lf 13356277955)) (lf 974965) (lf 139646903238746)) (node (node (lf 8412490009117514285188) (lf 1022424880303865918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12396716465226405969936) (lf 1711436585663037500) (lf 837768491972378676)) (node (node (lf 16040468623) (lf 1153049057485979662) (lf 16040468623) (lf 16040468623)) (lf 1712289) (lf 3342661) (lf 1144016568390221882)))) (node (node (node (node (lf 1204363) (lf 125352647884876) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 999895884366217238) (lf 1466419) (lf 1466419)) (lf 134705543946405) (lf 3490139)) (node (node (lf 5435957263) (lf 1144040757646032998) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559963) (lf 999902482375606308) (lf 105016045559963) (lf 105016045559963)) (lf 7584194605) (lf 1035926879268028468)) (node (node (lf 10805747853) (lf 124809469231136) (lf 10805747853) (lf 10805747853)) (lf 963880284776317062) (lf 9224480056518695862450) (lf 1144040757645852679)) (node (node (lf 12416524453) (lf 140752723837016) (lf 12416524453) (lf 12416524453)) (lf 48934106488855) (lf 3227913) (lf 1144013269855060020))) (node (node (node (lf 122887) (lf 8053801038) (lf 122887) (lf 122887)) (node (lf 93091568025198314593337364) (lf 999887088541499418) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 62129454243941) (lf 3375473)) (node (node (lf 1812127763) (lf 1022425976460066828) (lf 1812127763) (lf 1812127763)) (node (lf 103916399665325) (lf 7010609521500759752752) (lf 103916399665325) (lf 103916399665325)) (lf 16175194343) (lf 8926462028)) (node (node (lf 4228128783) (lf 140752723427366) (lf 4228128783) (lf 4228128783)) (lf 14027399367) (lf 8121147495) (lf 810742499248603180)) (node (node (lf 1417261) (lf 999880490666328078) (lf 1417261) (lf 1417261)) (lf 9076798002144061472918) (lf 3227941) (lf 102260621803578))) (node (node (node (lf 1253509) (lf 117656066408534) (lf 1253509) (lf 1253509)) (node (lf 12819308723) (lf 999889287967440928) (lf 12819308723) (lf 12819308723)) (lf 1080992019110461608) (lf 3219847)) (node (node (lf 2214797335) (lf 140754333843470) (lf 2214797335) (lf 2214797335)) (node (lf 4228358177) (lf 1153035866164822072) (lf 4228358177) (lf 4228358177)) (lf 141303419347153) (lf 1026938371845161046)) (node (node (lf 1351717) (lf 1044959920468590648) (lf 1351717) (lf 1351717)) (lf 12249124497688531386436) (lf 13872496542763149099064) (lf 94566053789740)) (node (node (lf 8707709976289488486564) (lf 999902480899211278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 17047478486) (lf 3391803) (lf 102262903619642))) (node (node (node (lf 10403045515) (lf 1144046255204073562) (lf 10403045515) (lf 10403045515)) (node (lf 1107989973884518550) (lf 7674701306558673305632) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1941731) (lf 837764097616855084)) (node (node (lf 7969822190145161576596) (lf 140752723296278) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 1153035867104346182) (lf 1613893) (lf 1613893)) (lf 974931) (lf 1035953267681312868)) (node (node (lf 1368103) (lf 138003609010238) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 1720444884832141374) (lf 8855274923874838855732)) (node (node (lf 1071953479747289230) (lf 7010483405318030360596) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 17248690337) (lf 3457357) (lf 139646433083468)))) (node (node (node (node (lf 1597587) (lf 1144040757645852748) (lf 1597587) (lf 1597587)) (node (lf 11289668610479358230546) (lf 7231970436092025864214) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 9003074083391570215076) (lf 3375461)) (node (node (lf 3288604689) (lf 139646433460344) (lf 3288604689) (lf 3288604689)) (node (lf 9224227823600260169882) (lf 1153035864822644772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389501005) (lf 98965107212340)) (node (node (lf 1319053) (lf 1022408385884373028) (lf 1319053) (lf 1319053)) (lf 1035945575395639430) (lf 991349) (lf 8926494840)) (node (node (lf 15637881001) (lf 140753059471464) (lf 15637881001) (lf 15637881001)) (lf 122610110881991) (lf 3195149) (lf 1026919679409291316))) (node (node (node (lf 1171591) (lf 125352379449422) (lf 1171591) (lf 1171591)) (node (lf 103916265447573) (lf 1153018271965249562) (lf 103916265447573) (lf 103916265447573)) (lf 66527500754985) (lf 3482023)) (node (node (lf 14161207443) (lf 1044959917515800588) (lf 14161207443) (lf 14161207443)) (node (lf 103916332548268) (lf 1153030368069730352) (lf 103916332548268) (lf 103916332548268)) (lf 1958119) (lf 139647037456460)) (node (node (lf 4228046863) (lf 1022424879364341808) (lf 4228046863) (lf 4228046863)) (lf 14564270277) (lf 7986798679) (lf 837764097012875308)) (node (node (lf 26941055082509) (lf 1153003977508569102) (lf 26941055082509) (lf 26941055082509)) (lf 8120901705) (lf 3309863) (lf 102262635069498))) (node (node (node (lf 1384593) (lf 117656066654294) (lf 1384593) (lf 1384593)) (node (lf 16577454265) (lf 7010555469509138186272) (lf 16577454265) (lf 16577454265)) (lf 1080992018976014504) (lf 3441021)) (node (node (lf 5972893717) (lf 1022418280415428628) (lf 5972893717) (lf 5972893717)) (node (lf 4094107697) (lf 1153029269363392572) (lf 4094107697) (lf 4094107697)) (lf 132506789224625) (lf 1144031962157006934)) (node (node (lf 88255274378863047984037892) (lf 1022424880169648188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12322920481182758551622) (lf 1007675) (lf 1026915281094344748)) (node (node (lf 8707709976289488437388) (lf 1153029266276384782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1826977) (lf 3522875) (lf 9371972912422530613306))) (node (node (node (lf 1155085) (lf 1035953266943115364) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 1153029267484344352) (lf 8120639513) (lf 8120639513)) (lf 1958115) (lf 1026915282100977708)) (node (node (lf 6107389979) (lf 124809469181978) (lf 6107389979) (lf 6107389979)) (node (lf 6778626117) (lf 1153040265822011472) (lf 6778626117) (lf 6778626117)) (lf 111830139851395718072385586) (lf 125353386246244)) (node (node (lf 2751782949) (lf 1022431477910601798) (lf 2751782949) (lf 2751782949)) (lf 14430134467) (lf 9445881521099734106302) (lf 963869282075770932)) (node (node (lf 3288703017) (lf 1153022669609173012) (lf 3288703017) (lf 3288703017)) (lf 1876195) (lf 3244369) (lf 1080981565829988428))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131948912263244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686289) (lf 140752387735572) (lf 11879686289) (lf 11879686289)) (lf 59930430971941) (lf 3424599)) (node (node (lf 11611021453) (lf 1144039658134372452) (lf 11611021453) (lf 11611021453)) (node (lf 1531963) (lf 1153040262600785952) (lf 1531963) (lf 1531963)) (lf 2056363) (lf 94567060668460)) (node (node (lf 12684894363) (lf 1022418281220735008) (lf 12684894363) (lf 12684894363)) (lf 125357748953220) (lf 2007219) (lf 1080990363466727526)) (node (node (lf 3825541157) (lf 140754334302278) (lf 3825541157) (lf 3825541157)) (lf 5570600981) (lf 3195139) (lf 1035926877187457076))) (node (node (node (lf 303109) (lf 139646433427532) (lf 303109) (lf 303109)) (node (lf 1482805) (lf 999907978994302998) (lf 1482805) (lf 1482805)) (lf 108203214782563297027211302) (lf 3424615)) (node (node (lf 11879456909) (lf 1022405085738827788) (lf 11879456909) (lf 11879456909)) (node (lf 33539064504365) (lf 1153024869840420902) (lf 33539064504365) (lf 33539064504365)) (lf 15906676909) (lf 1144016568860000314)) (node (node (lf 1548429) (lf 1044959919126413348) (lf 1548429) (lf 1548429)) (lf 7047028807) (lf 958565) (lf 139646903238780)) (node (node (lf 11611234467) (lf 7231844329804901122060) (lf 11611234467) (lf 11611234467)) (lf 122609976533143) (lf 3277077) (lf 1080962874669400116))) (node (node (node (lf 598057) (lf 8322482254) (lf 598057) (lf 598057)) (node (lf 134702859460773) (lf 1153024869035114522) (lf 134702859460773) (lf 134702859460773)) (lf 108807751488355205353373736) (lf 3252619)) (node (node (lf 12147957909) (lf 1022405085873045518) (lf 12147957909) (lf 12147957909)) (node (lf 8523341883) (lf 1153049059767681072) (lf 8523341883) (lf 8523341883)) (lf 13577312605488510992432) (lf 131950455947342)) (node (node (lf 1319057) (lf 140752723509296) (lf 1319057) (lf 1319057)) (lf 8560262142083443769540) (lf 2023655) (lf 94566322110508)) (node (node (lf 90673421238057828838834188) (lf 999887087736193038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 119311374549144) (lf 3309873) (lf 102262635085882))) (node (node (node (lf 7379454317793767374980) (lf 125352647884890) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819161239) (lf 999900283083882528) (lf 12819161239) (lf 12819161239)) (lf 909411) (lf 3383707)) (node (node (lf 10805780631) (lf 140752723279892) (lf 10805780631) (lf 10805780631)) (node (lf 1441185969646010400) (lf 1153049060572987452) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 9445818464107209818288) (lf 8322236423)) (node (node (lf 99517413531813) (lf 1044959920737026108) (lf 99517413531813) (lf 99517413531813)) (lf 12396576851988690042896) (lf 1711436586065756220) (lf 1144008871808794668)) (node (node (lf 16040468647) (lf 1153040261392826382) (lf 16040468647) (lf 16040468647)) (lf 2105561) (lf 3547567) (lf 9372026955618059157562)))) (node (node (node (node (lf 1204359) (lf 1035953265466703948) (lf 1204359) (lf 1204359)) (node (lf 132503030833321) (lf 6936696430122569564182) (lf 132503030833321) (lf 132503030833321)) (lf 107598678076771388835266596) (lf 3391835)) (node (node (lf 1187857) (lf 9372026979807314968678) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 6936768495413189017636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584194661) (lf 1144008872412823596)) (node (node (lf 1269909) (lf 1022424878290599968) (lf 1269909) (lf 1269909)) (lf 56630687948871) (lf 2056419) (lf 126452897906790)) (node (node (lf 11342766245) (lf 140752723771472) (lf 11342766245) (lf 11342766245)) (lf 12544308436063285182484) (lf 3383707) (lf 9371909858729212428340))) (node (node (node (lf 1351813) (lf 125351037190222) (lf 1351813) (lf 1351813)) (node (lf 31339638464533) (lf 1044957169407819798) (lf 31339638464533) (lf 31339638464533)) (lf 8781695141208057757862) (lf 3359083)) (node (node (lf 1543675923) (lf 1022420478901846028) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 6936804530807277813808) (lf 8389107765) (lf 8389107765)) (lf 8523735143) (lf 125351037075463)) (node (node (lf 4228128795) (lf 1022431475763118118) (lf 4228128795) (lf 4228128795)) (lf 5973352521) (lf 16443539636) (lf 810742496027377708)) (node (node (lf 1400971) (lf 1153024868095590412) (lf 1400971) (lf 1400971)) (lf 8191327264458147414166) (lf 3277079) (lf 1144013269855338548))) (node (node (node (lf 1384583) (lf 1035945568885227606) (lf 1384583) (lf 1384583)) (node (lf 9002857885867424759956) (lf 1153035864151556122) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 132506789388489) (lf 3449251)) (node (node (lf 14429642899) (lf 1022421578547707918) (lf 14429642899) (lf 14429642899)) (node (lf 2089151) (lf 999903583229427768) (lf 2089151) (lf 2089151)) (lf 141303419363505) (lf 9060712526)) (node (node (lf 11208532131) (lf 1022421581366280248) (lf 11208532131) (lf 11208532131)) (lf 13624688778) (lf 13872496543863466164312) (lf 8412679162496524402732)) (node (node (lf 130304007577765) (lf 1153018271159943182) (lf 130304007577765) (lf 130304007577765)) (lf 12765696388194831515674) (lf 3522869) (lf 963872582892437562))) (node (node (node (lf 9597722763) (lf 1144040757645852762) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974287270038) (lf 1153024869437767712) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 614443) (lf 3506559)) (node (node (lf 14563877013) (lf 124809469149206) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 140752388079678) (lf 13624713411) (lf 13624713411)) (lf 958547) (lf 139646433181703)) (node (node (lf 8412526037914533249156) (lf 1022431477373730878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16174948553) (lf 2089087) (lf 7896044232040197341236)) (node (node (lf 12819193999) (lf 7674521155976508391444) (lf 12819193999) (lf 12819193999)) (lf 2105505) (lf 3342663) (lf 117653516173388)))) (node (node (node (node (lf 1335435) (lf 1144039658134208588) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 1153018271696814102) (lf 3959857203) (lf 3959857203)) (lf 9003074085041039229124) (lf 3539291)) (node (node (lf 2214731789) (lf 131949717815408) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029098) (lf 1153024869706203172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8389501029) (lf 1035926879402246196)) (node (node (lf 12684894357) (lf 138003608764448) (lf 12684894357) (lf 12684894357)) (lf 1035937878814244998) (lf 2007157) (lf 1144040758250029158)) (node (node (lf 15637749925) (lf 127558584352872) (lf 15637749925) (lf 15637749925)) (lf 12618104419557713788998) (lf 3260681) (lf 8486529193584326639668))) (node (node (node (lf 188423) (lf 8322236494) (lf 188423) (lf 188423)) (node (lf 101716973740197) (lf 1153009475872096282) (lf 101716973740197) (lf 101716973740197)) (lf 66527500755045) (lf 3408241)) (node (node (lf 3422773267) (lf 1022431474018287628) (lf 3422773267) (lf 3422773267)) (node (lf 12685107381) (lf 1153024870511509552) (lf 12685107381) (lf 12685107381)) (lf 17114734831) (lf 9060679756)) (node (node (lf 1812127759) (lf 140754334040102) (lf 1812127759) (lf 1812127759)) (lf 14564270279) (lf 8121147479) (lf 837764094731173932)) (node (node (lf 33538124898341) (lf 1153002877996924942) (lf 33538124898341) (lf 33538124898341)) (lf 9076798001593970114710) (lf 3260709) (lf 1026922976333365306))) (node (node (node (lf 1384581) (lf 1144031961552732246) (lf 1384581) (lf 1384581)) (node (lf 12416606359) (lf 1153011675298037792) (lf 12416606359) (lf 12416606359)) (lf 8855486620552901755048) (lf 3375485)) (node (node (lf 3825410071) (lf 1022405086275698708) (lf 3825410071) (lf 3825410071)) (node (lf 4228325425) (lf 140752388030520) (lf 4228325425) (lf 4228325425)) (lf 141303419347121) (lf 1080981567373705302)) (node (node (lf 55528894308389) (lf 140749837197368) (lf 55528894308389) (lf 55528894308389)) (lf 12249124496039062568972) (lf 1024123) (lf 94566322225196)) (node (node (lf 8707655931444491223180) (lf 1153024868229808142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1827033) (lf 3440955) (lf 1144016568389943354))) (node (node (node (lf 13624270987) (lf 8322482266) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 7969849211738563002400) (lf 1515577) (lf 1515577)) (lf 2056429) (lf 94566926090284)) (node (node (lf 1269787) (lf 1022405086678351898) (lf 1269787) (lf 1269787)) (node (lf 5167947843) (lf 999917877820325958) (lf 5167947843) (lf 5167947843)) (lf 974899) (lf 1080989263820882020)) (node (node (lf 1324080283297005574) (lf 140752723623998) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 712787) (lf 1720444884832075838) (lf 837768494790950964)) (node (node (lf 1071961176731369614) (lf 999887088138846228) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1153043564894748832) (lf 3490125) (lf 117653784674380)))) (node (node (node (node (lf 1597603) (lf 131949449314380) (lf 1597603) (lf 1597603)) (node (lf 1482931) (lf 999902481436082198) (lf 1482931) (lf 1482931)) (lf 1892455) (lf 3391845)) (node (node (lf 5436088337) (lf 1022395190134030348) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 140752387866660) (lf 1548349) (lf 1548349)) (lf 8389500973) (lf 1144013270325116980)) (node (node (lf 1548449) (lf 1022413883442593828) (lf 1548449) (lf 1548449)) (lf 1646665) (lf 8121131061) (lf 8322482183)) (node (node (lf 1400875) (lf 140754334580840) (lf 1400875) (lf 1400875)) (lf 122610110881943) (lf 3244301) (lf 9371972909123995729972))) (node (node (node (lf 1237127) (lf 126451891093582) (lf 1237127) (lf 1237127)) (node (lf 134702859493557) (lf 999900282681229338) (lf 134702859493557) (lf 134702859493557)) (lf 66528037642341) (lf 3359091)) (node (node (lf 7748434236364146507923) (lf 140752723214348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1153035865627951152) (lf 1564735) (lf 1564735)) (lf 2089199) (lf 9060433998)) (node (node (lf 1318945) (lf 1022435874480783408) (lf 1318945) (lf 1318945)) (lf 15638012101) (lf 17114783975) (lf 9371783753541599313964)) (node (node (lf 33538393350157) (lf 6936669404126758780942) (lf 33538393350157) (lf 33538393350157)) (lf 8120901657) (lf 3375405) (lf 102262903504954))) (node (node (node (lf 1646737) (lf 1144031961552978006) (lf 1646737) (lf 1646737)) (node (lf 12416508055) (lf 999895885037305888) (lf 12416508055) (lf 12416508055)) (lf 909421) (lf 3473789)) (node (node (lf 3825475609) (lf 1022420479438716948) (lf 3825475609) (lf 3825475609)) (node (lf 4094107681) (lf 1153030368875036732) (lf 4094107681) (lf 4094107681)) (lf 141303419117745) (lf 126452897726554)) (node (node (lf 88255274414891845003001860) (lf 1022431477239513148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12322920481182758551566) (lf 2089211) (lf 1026915281362780204)) (node (node (lf 12819243179) (lf 999907978457432078) (lf 12819243179) (lf 12819243179)) (lf 14967054497) (lf 3350935) (lf 1035930177198932026))) (node (node (node (lf 9887652990688889487364) (lf 9371981942711529554020) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11511308765289616048152) (lf 999907979665391648) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1958091) (lf 1035922481221517356)) (node (node (lf 12550627475) (lf 138003608715290) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 140752388227152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023669) (lf 125353386279012)) (node (node (lf 3288670247) (lf 1022435875957178438) (lf 3288670247) (lf 3288670247)) (lf 14430134419) (lf 9445881521099733975230) (lf 98962086920244)) (node (node (lf 3288702993) (lf 999902481301864468) (lf 3288702993) (lf 3288702993)) (lf 1892579) (lf 3260753) (lf 117655797940300))))))
set_option maxRecDepth 524288 in
private def p18043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191427e45998c7e13f210ec5c9043901262cd80488b27166402445918b2601222c3c5910091001e2c3800697af0bf424c852706ae01f40ed8155081d17762ee85e70ce22d125e5c2c701fa0a3427d8559051e11bc27b846b168a183e334865b0c1e0f3a5b5c55916d50a2e2ae828a85271574149428d8aba0a32148c55d05212c3e2ab8b0e879b156c1e643c98ab60f221e5c55b07950f3e2ad83ce881b0fe4206440f87f2103a03bc03d00ed2ea62af8ba896ff00f45bf4ba787fe2e9a5c8c1a5172115062af8540966300b45984b4b89662d2a596c56116592ca60c78b28863b010c18e431780860c5a18ac04306290c6e021831a8aff157c2bf457d8abe15f22bdc55f0af516062af85809607157c581416d805e05b214ec561053910c61ff843081a300fc068408d807a0232044c02b0111032601680c888330ff420c442f87fe10ba216c3ff085910ae1ff842a82d700bc0b54173805e05ca0b7c02f02dd05c60178170860300c4180430580620c12181c03106050c1e0188306852f158414b42998ac20a6214dc56105350ace2ab82b288370ff420d441d87fa10725e3c03d17952f062ab8bc6976300bc5e049ab894a2ec20ddc1bf037626aa5eac32317450c6602480c30b4a164a179c31908020bcc28a41b38a2a02fc5e841b1890a06cc0d8851517a70df41bf802097a31214241807b16992f3e5378acd05c62ada5e6c4af08492f2e052807780ee02325e4c1ad059207da5e3c55b0ab221ea5e2c043075d2f0e56b82e31515295652a89f7045e299a5e0c04f002205ba5dfc03f008209d25decb070c39174e2ab85d296ef148424b855716ed2eee29084970acb155c2b24bb985620a9433a45c18c7a17025dbca97140208bc5664bb5805a00bc46f8923045e25322b3c5570acd2cce1658ba88ba7159459985d28bf318f42fc4bb3858a2d8e2ab8b630ac9188e10b82328b9b188c31e85cc976300ac0178209034a075a5d7c48109cd2eb60be8932973b01245ce8082975712e40d682c903f12ea625b857c974f12d42164ba596421782323c63d0c45108e25784228b2b191c2ca804897470dac2fec5fd009116ce02485b302b52e86310864f0cb9261e07480668b57194c2d540f181e2261a320c65b0c8213f22d2c6550b492e7e024807f173b16742c9499f86e2019a321c64f0c8613f22cec6550b39261e0558066926f267c49b8421130d2e6e04381d88ee70abc1528772973301240ae85b38b66164a2fec5950c8e17f22dac6470b692e5e380870300cd2c2658482e4972b03cc0334b9383420aac1474b9184122e3e25c81f68ac72c3429184630ac50f461478b8b07a12e3613a826d017603a40684b5d8abe12fc5ae4b8b8bba179c30b4b7b96f615f2303c64f0c0d19962f385dc8c5318f431445d38cca174c2b9c5590ae613dc1454b899642195a5c3c4c703f607ca591c6570c1b199c2e9860d054a2c2e2ae82c101fa2c2c146846f16452c2e1608b0a967f0fec59f4b858a7212bc2b84b83861e108a5a7c50b169d2e060d6856104460b2414b4b7f8146023222ac45516fb066414245978b2e01222bbc5590aed10a621484588b1f12ac2c74b7b8a1a0a5a318c4ab0ae111c631884708a8315042bd46598aae14ec2ba45898b1219625bcc36309912d1e2ad834b093a2d1a5bbc6570ac92dd60d6848a96e715840d682cd097e1604286829c96e30d2c586458f8ab6142c2c78b4e966f15840d682cd097e0a5c28685808b1f18342b8858f09da2cda5b7c6670c192d3e2ad83cd079611a45a74577858a15da5b6c5590aed2dae259857696d30ba45b3c6590cb6178a285c5570cca19a42c785890cae183c1e683cb08c613bc2b143b58ac20b342c043af876a142c1d74b658ab2158c5b1cb4116c3156429c84af0ae5109e1fd842696bf12742b6c5230ad92d76166857c96b70b3c2be462f8b1e18bc2384615841207522c5c58b0c29179624e855916b6158c32b858f0c1a19942f24b5b869a12cc2ac84ed09de15c458f83c896b3196c3074b578ae22c7e58f860e96ab19a42c4860f16a70d345864b518402131a313c6270cd52d3e27a8570969b10042018020969714ec2b845f58c7a17d25a4c6590cb618da5a3c6690b12183c332858f0cae158c27783c8968b15642b94b43840213225a0cb330cc9189e3278626967f0c3c2134b3d86ee0e5a59dc4911673155c2b145718ab215c259bc6570ac52cd63068b338cce195a598c0b90191165e3198596817b089428a80bd04dd2cbe017818f029e05ba596c221052d2c162a38b04965700b407680669653053c0b64b278ac206a42454b25834a12f40fa45db80860ce403345b38caa16ca2b5c5570ba6176c2c7858b0cae18541e583cd09de118c2b54b2389f60f3a590c6670ba52c7e2c48668962b0fe4294849b16292c76306837905fa163c300838a882f0ff420b4b1b82aa07ec0e145e58ab212cc1a6857109ea0f222c6c58d0bc90ace292849f0566159258cc5590aea15dc276845f0ac92c4e14684f116252c5e33485d58cb6175258ac159081d2c4e14784650ac92c462ac860d0c1e163c2c486570cd2158c22f8570961f146424e8564961b156c1bc83c89617156c07e828e96131784583c6670cc915a624f82b10ad12c161ff84bd02f610c2581c5430b01115602d80610425114e229806508a9) (ReplayFast.packedGroup 6 0x2d6a664cbf90a9d331e32f8619098933162c4856499872c1c5c243858b96180c3218235070a154a31cc5510c0618e2311c2790c450a5e111829696a312545a84541889212d427044b7896e1502660cc731689305660a830105da0eb265fc6470c2532f62058355197717dc3124cb9867e0c1a65bc4ab058613e265ac0fd05192e965d282e48abf157c2a18cb3843e1452658c1a1051532be21981fb098d2fee336866b0c8e180c206855102aa2fea653cca70cd918de0b484a703a9186e30d86369907320c3354cab99561542656c43f081532ae30d864a99532c1c5a24ca78c32131a652cb070ae1328e2928ca185521592618c4a71861327e25e81f29937008c04d858688b70d1422c841d08b632662518458992f0f9c1f284e694e714b420e45df897616022dec5930b7a080a2d1c5df0b450016002817694e3167c040431b86720c6a216c4910a4a0abc2b242738a8e12f40bd842c84d709cc286826a90b329c453b8c9714e60c8c64c40a18142216264bca7114ee326c18f83c714e2325c53b415382a605ba000c0c3000201fa64ec4130605326e64d8a7714e30cac538832514e60bb418f83008b73166c2d845a98b7216a264dc3c51936326664c8a7499370c7c191832914e62ff45384c9987e229ea64bc39d14f1325603780a1011915ce5838b210ae5178e2f185e10baa2c1c2b94c938a26142413844f98aba13cc23885d90cda15ca279c4f309f232465a28c8f962e0a2a646c19302dd2e8e197809f1745322e2098306990f15843968561190e32263bc82a30e69321e2b08c85855a0a8439e485980de02223e6c7cd054a2162641c6030aa1320628d85330aa219443248647160e102c63fc45f168931f65d0840a98f713dc145423d81da08f4142497f92fe24c4210899298f3017402d828498ef31dc3b282a50e7531de15882a30fd131d629c8b610c4e108a639c6030cd5056e0a5815a98e307340b6472d85620a94157872c98bb088c62e4c6f8cae2c1c63745ad818616942d64c6f96d620ca636c5cb046931ae0d68b2c98d306242cb4c598a32159a2bec52317b90b2e11182cb18b215f2633c49918890a3610b82a1051931761648c5c98cb0d2c1ab4c638a6615d2319c2cd0c65318611182c9186915ae07e856a98bf02ec0684c5d835a0a7261ac1ad1869316e337866116da15d422f84ed167115ae15282c10ad515f62a182cb0af93166240829c98af0a9431e4c558a6630ea149c6170b161994337829298a70564294840c85270b1c5b6857508d613dc1494c518a46159a310c543097e1882627c5350c8531360d281d8989706940fb4c498a5a1452623c0fd05210ed625f83b4984f148c6134c4585fa103a621c16904a5307e15b8221183d31062918b38965b0adc5964299856e0a6261fc379079530f624e8c3a97cb14b45f24c3b96722d042ba4c3983620a6a61bc52d082d30d614e8113052d30ce037802087330eec1cc4c3182d2106214cc221053130be28585748ad715ac1464633897e06b43194c2d8442093a615c2c516d52fd615c8bf4985305a4253841c984f12745c68b70984b0a8c0d0828e98470ddc1c54c218442145260fc1ad053517f62fe8368980b12cc6024c1d892e148459c4c1b83522cb260cc533181b30345b84c178a662c461bc8b10982b0bc41804c138a7e12ec2bd4c11893e0ac42b24c0d8b1619bc607452b8a56190a588c5230793158c58883c90cd23032607c2c50ae930362348570981710cc184842a9813162c1e54c0796821592302c6050cc12ff6176831497df146429b8bef07762c34184861117fa10aa602cb550ae12a065428a8106b62722601c661167130062918b9297ff146c2054bfd8c0610cc2a74bfb84ee0932599c2fd16652fe62c4864a97ef146c21b855097eb06a414d4bf38c0618425f8c2b705352fbe1bd83bb161a2fb61cb86070c212fae0d6829697d32f7c1e645dd858e17745e54bc397862b125f3c4370cb7126432d4b3396662dc25f2c16904992f8e3348b5916e12f865aa8b8497bf2cd42b24bdd893e15925edc18d030218b22b1cb590b12158a5ecc0cb0b56161a5eac07516fd2f3603a808c977f12fc2a04b9d88160e2c30286249727127459c4b83893a2e0c5c6cb3516712e0e1bd8b7b86960f220b9c19302e5115e0cd845696b70d341e44b33871617bc3084b1386960f32333c49d16c9196e17e840a8cab066c22d4653886e153a327c3bb0a9d193601d8bd48c8b008c5ce43d18aba0f4231fcbbf1719158e2ab85628c7b155c589463b8a7a2e0a319c55f16f518b61fd8bcc8c57157c59946218abe2d6a211c3fb084503c60cc80f08c3f15745c945698aae15a2147c55d051d102e1fc840a818700940614161804e05820aec02702b9057e013815e82b7009c0ad42ff80520bfa03fc02300fd020601180808107008c04140cb806e032a0bbc03902ed058e0138162862300ec18845758ab215d2212c3fb0849186e32d861e8b33199c2cc45eb8c6617aa2dbc6330b6d168631985a08bff18cc31545e78c6617fa2e7c5e70b9d170e2f385c28c0b186c30245f78c3617da238c63d08e1186631e863a8c07193c32645cb8c9e172a2f7c64f0c0517b632786208bbf177c2f645c98bbe17ba2e3c6190c5916f630c85c68b7718642de45b98c3216e2003c655000d166e32985ba89fb)) (q (ReplayFast.packedGroup 6 0x351c6aec0f718b9356e15c8b809ab30a7c5c04d57856e2e026a3c4a31a8e20a26a8c433089235426aac545174d029e05380889aa7042c0ed4d518aa214d444a4d4f87762182694c4a108e12cde59b858485df0bbc1a74c1b943e04c44ea4a1994ce34a450c4b73856a306a59bcb7307b6044c59b4d4d86f2352e1a683ce96f312b45bc4b7387b62dca440c881086e22326a4c43f1121351e4448d458a4e0bf46a28b129593184c558c6470bea2f5a532cac915620b845324d45997e103a6a1c79504f221e26a0c5370776154a69fc0ef01912a3e1568a8e9a7b03ac0684c9f82f6327a69dc43910fd34e60f98b7f03f1338e0208ce29a6f0eec56041c5892a071269ac55b06f2190232cc2c50cb134ce5a8862f0c6934c625284e69a5f05ec2a3827304da10cc13b8550977f0f4c5df4d2d8972082425284e303aa10cc0aa8d2b892e14842064d2784422fd2653cca70a660b7421f8c83990609a2653c4ab091e09a421f8ca6970f12f4139817b08662e1a68cc65708d6349a682c1a5094a122a678c0fd16da15d4235846909ea0f4231cc639098d170e2e18662980f301c5a2499f86de267a658c217054e32c261cc561187108e60768238965f11d45974ba381c22e8a0d8c56103610bce02182f29847148c6114573854615ca57dc53315f5116e0ce845a89e7119c2794b338a4e2cca66fc33b1a31036e06d8cf086670ff41994cad82fa337a4adc27712b52fde29a8bf698e3065c682416f832e05ba32ac3430ca90976072825c82b705f40ad4bdb891e32b25d6c475175918ee258863a8a83128c2a0462d832631c2315c53917b5177e29c862c884714e421140bd8a8618aa01ac035017914fe29f85de985314b46144b29805e2ca2694c13113a1188e28f8622989b08246264d2796420a2a148cb8b0521324622f8465192134962a38430972b06645ca4d23897a10ba690c19302d5347e1a184dd03361172682c33f1a0930de0b58c3702d9168e032805f0972084a023c047008a020c2d182fe814b02945e64c8b867e322a0b7c41302dd347625284e49a37004c1804d19806202a403380130605345e05480888cab137432a4d15893a0d2c1aa4c218ac23082689c2af04f22eec5fc8bf6964f2fd45938d11820203fc5a649e586920d5218bc335062d1f8658287e093bf27941ca89de95f714642754af793ca2bec1ad8af6951f05645474d0f874e0342305c5970c160f02686c59d19f90c562518418803b007418a4d0b80d202440404d09829605da683c34100cd0776052808c83a7074c23d81dc9a0b104c22c4d03866a0c52680c0f319f533fe19f8302832305ac0c8816e989303cc1a283c68667087c62442ed85da0ccc1804cfd80d6020212ec0b901a1095612e82550a2933ee0ce82848017002c007806699f300240068066800316740004cf785de0c0a121c19d08b108e6064823904861452326c187004e037c04f864c993b0e7c67a418f867e32720a7c18f029d33d60758c5e99e714642b24573858606842b941ed83c207b42454073815201cc0444cf1816208bc0614cef81d60e7c0684ced803e05ba675c17d0296057a674c19d032a10625fec33317f9256e4a782d912b523ce1ca88f2927324e449d82e3129924e616f82e11271253e16f82d5129d339e03a8b4c975b12145d64ce5807e01046494ce3807a07e2490c8d91242253411888dc91a3024c4684ce1960e15d25d6c1db191a076240fc8d701ba244a40dc3530136020a3ccc3ff0f320bf440f879b886a206a3ccc43f086e0bf440c479787fa0ffc3cb879b08721e620c4c189175a249a66fc23102b5337626d845299b7096c0f948e381c203644714cd987122542597c48519ae144428983fd0a0601045978b4d049e097c05f4cd7805e00ac0ed4cd5812e334e035807e991b0ff42018c8c8f4f1e9c3d148d999a6237c11588d899a708b41178922831306240c1891c8b67052c2d948b7812e027c45b4cd18b2a16442cf80018b4a000237dc6fb11ad25b61208414919300e401a88c880c7018c032828491c323841c4896c8f4f10d43d34c3187fa0ffc0ce845900c60a1220ac3fd08061052487c409121d2e7607485090a220ffc20083170765276e4ce8995932a15344ac499187fa100c0cb816e9303126417e8b9c91ab25ec1c489948df7243c1c489128d370ff42008302885325541718942882b06540b74411923625641718946875726044c8839511dd0e8610484e284d312ac2998b44849714b461840bd806e02f44de4191894e105a05ec039139a00ec4f080bd04be274c134852d04ca279c0c88339066627b412589dc832314b401c89cd007627841d089dd032227b4125c3a513960e2412589b684d300ec4f0826904ca279a134cb31136e00ec4f0838913ba0ccc59889b7017a00ec4f082ed0742104413489ec8323064421443a58a9a102437d43a185da0c0a134c0bd0072273412f89d30a9a1a6c1c4822f13ba272c20a830284cb03ac1d08337078d02f61d589c901ce00e44e6803b13c22354469826704d2099412f80bd074a03421d5c039139a099c12f89db05b2274a1d2c3a507561452598c0e51661053e0a7816a995b146c65644d189b213442454cbd85fa32f2652cca50c91333e29d837b079113ae603857089d313ac23984e88c770fec31d4ccd966a0f3a665cb39166a) (ReplayFast.packedGroup 6 0x12446034b999952195a5c6c2c30a66156413c821705422dd41c284f388da13ca5bac2c30cd6318a599c0fd16470a4c27e4add89722dd24f2cae315ba0e2450046238972341230fcb8d16a50f4611082b707a110665b7833287a30b345f540c7843e031c141824e86fb068415183d0866703f4589416587fa3084110837d18720ccc080816517a50e665ed838d8bae18721bfc37916650be61bb838c85ef0ddc1cc41c7843e3542067c0cf06fe02fa043c0871ae60a9414a85830a46159c32f865d0cae198c32385f50b962c842c68b2310f2203424e81c71a861e543118d7f1b020bdc2e7875885ef1e540aa86ef0dd606d40d2820903ae01f410b82c10516359c17382e503460d5c0a1818505f22e620e3c087052a160c591880d093a1bbc37588790a4635cc15285670cbe191c25c8c450eb2087c6bf8d8110d214b40d08227093a148c15285670cae2c8432e86030bde197c2e085f50582187c14580fb01f213ec27b8219083210cc2a8854f04ee09f413d83bd193e05540e181c7013216442d2800701860bdc1c84419834212741528419082e0d8417a89e51a69360632d8433086e358a6bfc4d3094609cc4348be710dd311625282bb034a082431b8c4503a92c8e0438523164635ca627c44904e52c6e1fd8c4e8833128c2728b1b083125c61dd864f12e20e2a6bec4371039310e0b48a73188612326bac5ef0a46155c1fc865b05fa190c2a5838a836315240d84d73852a160c0438d751ae61f044068c5d0f0a0abc29185670cae2dbc07b8d769ae70a542c18d731af731843eb4d7981d22df26bac2950b0635d46ab87c09aef35343fa4d75852a160c6b98d570fad35ce613808699d3092c26d8ce88bef148c2fb85669ae320345a987f49adf2cd460e4d6d97ae21a2591c2a5164535ae0bd886e9acf11bc1a5828b042e1e526a8c2bb17c92e66173823302822e6269ac60d10712fc61108bf099770cc42ca4cb185fa2792622c155188a21a24b8c43305ea105a470c8e112e116a62d480c2988f0a9460ac52316472c8c2b34ba5886609ca218c041008610c25c5c12504a12d6e29182a509222c2e2b285db0cad1f1e29187d306f22ce432b8b6f16b61f1a328c3790ca12c0e2488c408ca335741e540b18162030a312c4390a6a15422fbc6570baf2dbc5b845cd8cae2dbc61f40878992021c44e44fd81fa3532207c4ad098d102e5908c46851b0b0407e8b1317160a321f0c36313c90a56264858481ff126c205408787d603fc26487ed0b0a20a404387af04f20a541f0820909f90f8613c84b90542085c28e840f10f617dc1f08888852b132407f87ed0b0a021c3d784b904f220a41f581fb081e173414a87690b9f0b046584295899221ec26480870f5e03fc3f6882903f60a842fb829511111736219851d0bb2175c32386030cb63544444440f89ca34742518769081e2222043c4c9105216141f580ff0fda21ec04385cd0bee2224251852d0b9e136c10484190ed205540d084a10386176c2df45cf905221ec2fb88890946087c3958ce90582173a2fbc51d05fa126432845cd8b0a147414f82a30ed2129425c81a5041234740ec8637086601f444482fd0932102c144ccbb18c903d614180c7019a03d2043c8290696157428e81fb010e17343b481a109422c2c444852d1ad610cc224889507f614d414485cf8ed206846b345cd83f620a4395851d094a0aec10f8ce911120bf424c81f7034a102c0ec862500fa17dc63244fd974a1da2212c17508490f4616083d0881f1284150851d02b20bf431185cd081d0fc61fd84b108e10a56264858501fe1fb410b82790a3a0a541f0c4491aa22254581864a852b0de426485850972129407f87ed0542085c13c855d0a3a0a541398d1d112a0fc41f0836f07f62c0c27e864b0b9e3504311886102aa152460a841a85130b5c2a8864b16b234d41448b129ad7128c25c827309ca105c44a836105ea0fec1aa884b0be235a6258862e9617147417e865183ee102c30e85db96de2c8458541f7886610dc0fb40878e561c9c10f81fb0a3a0a7c15182dd0ed212940d28ce903b20754444808702aa059c17e8499081e191c3288d4117ee218444a8273160a176c0a28283018e03341e280f49acf0f444144ce9857614b4614824b02d212345f28ce9067e074c0438b2a9acb132426085848c9f14743274d6384e621ba147c3cf08de0a3a6a0c51d1a812c0e28e8b02898b12b42624bdb85fa2f6a6b0c2a10c45357e0bd826c9a8f151c0bd8270993f29cc1288c4385ea03041c8464f8a6e193a262c3630989186e256843f091e0bf41b18bdb0c3613125d2c2c105462e946584b0387f614d469a438d87760e321c2c51d070913261ed84bf897e0b3c58143d186f203f41a583d086a30d44264433394e6310c20c42f19852092c19982f118850e6629b839898870cfc1804bf38926123c40a4b3785461d5a246c52d18850a5629a81f784e6225207fcb370b0622740fb820909ae136c1058d5718ba1ebc07b8279097206b439587270ac203fc0808b4d10f6122c4148b130c22180c139889517ee22241a782ef003e30dc20d41f7966e160c43d8b370b0622746ab87af18ba14746ad8769091a09e425c81ad0e561c9c2b080ff02022d342458b81052a07dc5e384e50866327c44a8535105215445f98b70891b1234251888902b2))) (q (q (ReplayFast.packedGroup 6 0x15d433485d5179621b2296c5dd101511c615282c302f2086c2388c63054619b4323852d086610dc13987628a5b196c3a34471843614cc0bc852d0a2e0a9423882c3194e318c336866b0c8e180c2a6854f086609cc440454d8c2a153432d88208c2b14cc5fb8551174a2232238c21b0586318c152853302f2185469a8471106d18564058b330fe511c6336864718ce055424c84a5053e15641fc84b3069211c40cf861496830a94564cbbb0cae2c1c5644b2d843614cc0bc8517092e0b1461d4b0d84e61f42585c7b704352b26161857490930b0c591428996822db210dc1790512086c2b5c6690b12307210dc56b0512086c162857708d21f76586858b18b515ae10d82890ad6195c5838ad08ad73004404421b8fba21e42b587dd0fd605e414484970436145c4248565053e0ac43b384a50352349c07b882706962b22424c7dd0cae2dbc5a988488ad71f740bc8289092e145c152856b161621e2591cb6d0aea11ac63d456b851205e41528bbb0cae2c8458384970a2e0b0c152856b08d62db2568cc2b106915ae2e9828b096613ec670883487970f2c27d856a9057307432b8b6f16a520565ef8b5285130a2444e87dd8436160c310462f86f20bf41c845ad815e034c2d64289851205e441287dd108e12642ac83f909660d2431784710c3a19b432d8b45086614e413988908fbb355c16187e885130a243b281a11aae1fa2144c2bb04360824252887708ca067c0bc81d503b2055403e882505fa0a24633448f960e30aa10dc21b0fba12ac24788771012300432b8b0716da123c10d8b8510d60b1c11f87d28fbb05e444b84970436310432b8b0710862dac162821a8fb314ec588448f843605e428b848f0fb203f45918846891f086c0bc8517091e1f643f4448f8ab20fe43ec8897108e123c2568c2b069a19b4334847116b2067c5f88d4c8fb30b1424b861f0ac6210c33485cd89562db210dc0870c4205e444e821b0fd621e444c848f0b9a091e07b8c1e843722740bc82a51776195c306887882f305e4296821b185e221a10dc1790a5a086c6ab87d8843714b40bc8815054a086c33485891b35086e615883c82f305e410d823f85922e0411f82468f6f14cc6074463857e2cb210dc815043614b40bc8463102a30042968d9d0f6d118e29985170a0e197432b8603160e34bc15f8b4509662c44417421b82f2086c23180871825118e10d83d309fe05e425d88150a5a118c42683970cba3004402446384360f4c0bc84bb102a14b428b837908c620ac665849d0ff1118e28b84ff17de0e5c231865d167116a6152856684932c4c59a8c00843714b440a821b1802205a10dc52d102a086c1648d9f0fb9091e28384ff1abd086e2968815010e31ac10d87dd16e60adc3b082b115b5086e2968c6b010e205411382a515b608fc123824905762b4454c8a050ec209ec13e8d290432086c2d4815e98d70b0463587dc90770b7426345cd8b9a31020bcc83b185e368425c81789b4320ec043852d10fe368c40a888308a610e46358da10fba1d8415282bb15cd05e641d852d010e368c0bc87611b43205424f852d18d636843ee417992e21294104817909c6139c1a184589b4720ec16488150a5a0b3c3ee8da1093a205a6d0c815054a14b428b85651b3f195c30688689b3b20541528d9b902a145c2b3483b858a14b46cd883b102a19a42c48c010a5a201241dc53316c22d14259883a9b3714cc58888149b330b0c1528b451b2f2d0462848158a5a205465fc889185f021c31048158a5a22142998815181a219a3efc439086a22123e8c7b90fbd1f165b88cbf18cd1ee63dc8c010cae2dbc3e88b530f89300e5a38c5b0aea162c27a8b7a973712945cd4b4f8156084a285c50b169e30bc5b6858b09da117c6014d958176364e03a81029b230d6c5164d8f93d604c45184d8d84f2147c2a84d8b84022de2318c53b0c6115c629985709b132db4543c5630cd116ce0be85b294fb2b0c4fd8389157527e653e8a87071227e26c3c65b05fa0a226c1c43308352fc607b8bf09a5734ac5d08c1c8c6f069410482bb0c6d2c5e1638b1699e30ff46c14add8ac22b72633c52718cd109e29c84268cb7149c32d4bf389222fca629c49b18a52fee28d8bfa896f160c1e984b696f3124c5bc4caf841234721d0c4a509720e8263fc64b0c9216245838c7e9733092c6578636962f2f2c58b8cf092e3069425c820903e5155e25c81f4839f06940fa41c98392073c245442f896a10ba189c44b0a8a12d4189842a88cf14744b840c99922301a007c00f019111862ab846108ce2e6459c4d438246074a17cc51d05f1032602680c898db31b432e4d2983420aac6a18b8905152f9e2ae81a1069234a2320c51d17cd155e2ab86410c8619a432e8c7e9b0b14cc3184d8387fe114c4ce497186ee25c26c0c4b50a8e0e5a6bfc48103b1105e251841698ff31fc59c4d73896615c26b4c4370bbd359e1fd8d68884f12bc2134c0b872e1842327c65d072f14dc1dd83770c0e180c1cb8c0b0c9d350e155857c9a5b06946964cb999720c1c19d84e48b7f15cc2df44a18942350a6a8c02f005a094a6a1c4b3069213e269acbe30ae92b265648b1296af2d5c5b84c43894e310a5edc269177a2f6a682c37919c303f414983ca9953162c5b843858a6a0e125a1c4951685327e6708648988b151c5d34beb8956) (ReplayFast.packedGroup 6 0x1fcc15d84ef05e710a448c847d08ea138c1fa84e481cb10cc38a80e505e5097e688829c81cb097c07283fd110e10cc19a808713b50cd61fe80e50e2a10cc12f826f01d60cd4329820d172d194e23e847506821c0a19ac20b0e29039638a833504160ffc32988930e2a10cc12f8701066a223c672826f0e2611f423a808709c2210c4ca80ad01ca341a389c3ff0e0211f4241851307fa11d420187f3032605b438982a5164e1ee2389c08712d1194e12f833504de0ffc3808ce508661c5423e851308ea140c3298c8d0fe6064c12780e5133e1c0e04384e08ca71c0c1ff888f04be144c1fe85030e26093449182af0ca51c4e12f83350e2a144c281871304be0ffc3808ce51a223172381c25f086e3394289850302aa1c0c3d283ff0e0211f4241851307fa11d43298159164e1d9a381c155111e097c19a843704de339438a85130a061fac15287030e2708245c582bc8e0705541ff8701090a144c1fe84750a0609344a6865302b223643b380b90f3e076a19ac3350e291c0638984370e451a6e6be8826866b10cc179c47508fa0bca12fc43308ea1c5423e825f05e7021c271425f911e021c12f83ff0e2e1c54219847508fa13840cc833505e625a219ac7f3125210244bd833b0d350bce38a843308ea11f4270851307fa0ffc281829f055e194c1418d51133d097e38a843308ea11f404384e107fa0ffc43f82f3130a108449a825904be07944bb88f5027a234a179c3fd0e061c0405681990a12144c28783ff0a060cd45cb8b95173a0bca38bc717086e1c9244bcd110535223e1fe83ff1112225421b889c84df1424289826f03c6324a446c90f1201222e2428475110708240eb42a7854e248a422c88902b21da238ac715010e2112440c8db071224f2438c929128e06f445f485b9252256411788e6908b33c41ff8845087e10d4449484587fa0ffc69d88868987130c4a348438a26140c12883fd07fe2674494895911ce08bc32948418a12144c0f481e504d920ee0ec8115103b24e4484890705ba24123f9c3fd0806072c3f1c19302d91ec64ac82df12351e9615b824c8e2b1e9404383fd11060ffc38a888e8f4b0ff41ff84528f3f02145a647478176339a38ac3b5086e2672388c3430af5194e3d6879f086e1e9231fc4b9179118f652b89a9037a298230dc49f19e5185e63685648c1b127428c8439198e2e4a2eecaff15f20d6c4f5457f8a6a194a2b8c4b30ae115360268051078d0f4e28c8491095614cc1e9854d05a20b4c31c454d87a6146424884ab0a6609a4641854d0cd90f4e24885190bba33ca1dbc03f00860eda1e5c0e918bd0ed644b83b5058a21c4543860c876b226416785430ade0ed41e988430c26216c31486170fc615fc0ba83cb02f6222a30bc56f076a162c33086170cca225c152861b058218f22bfc3d30ade150c111863f010e0b2a1e9c5430ade0f4c2bf464f825a2762306cb6b10850ed61da87e30c1a186e07e88708c1b183444c43b5876a2262306c60d0aff021c2bf43b5876a3574306c3d310b621c4421837b1a9518165b086270bbd174e219863a89e313c42b243cb8a7a0f2a295c3790a5516ce24a8d328af70ffc1fe84588ad730045d08c668a7f068415582c30ba614fc2788c8e8a7f2d1427685d28a2f12442b244ef832e05b225dca210262275a1e5c4b1167d01c60388020872f0684151828a871b13ec27a84ef054a03261618c91019234642b24319816e00bc0168250847f00e42d940b7847e021c31080b6853303f41e54179894a313205bc299016e08fc0bc8c1d0cbe195c3238b6f0cb635c214cc23f10f608fc0bc80b7105209261c6865a8437125c63e8c1c83ef15ac32d40b7847e145c0bc821b03ee0e5c05b8c27053102de22184370882089c40e87150e220bf41bc84971802092432f865d0c8e17d42f78d751a2a3194317838b016e026c06e8318872f05e410d8437047e12ec42081f702f2086c21b823f09760e5c40e44bb83ee0a6411f839710710f4632b8b6f16a621120fbc179047e07dc10d439782f2086c30d81790436307432f86470cb610cc3208605047e125c28b861f10ea21bc42b8d6b1aa90a6611f83d1101a0f4411f82990f8220a40bc8c1d01fa195c5b7839687a305e41e8849709fe0a6411f821b0af612ec3da853f054a1fdc3278cf28af70f4414c8179183a195c5b78b530c1a1ec21e8c21b09fe08fc14c87bf097614fc400880b0fe6302c27e4299847e0a641e888288533307c14c823f101a03dc14c81791ade0e5e11f8d76853305e41cb82cd183a195c5b78299187d14fe1e980870af50e5e16684bb043605e427f853f183a19741cb8746853303dc14c474787a61fda231c1ad08c5141e2838b60884710dc21146058776181230ac2a50586301a302c2fd1802181461145ed892e10fc60e85dd895614cc32f865d0cae18643018b07098e154416b82688ad72e84600454d8c3220ea283cbbd0c8111c62998b40847f08fc585866916b230fc123823f165a11c4585866916b22d4c3e4423f965a086c0bc850709fe1534585866d0cd618a4301823f10da2fdc6b4827702ea0b24136423f847e153659684710fa914b62b58b8488e3086c299817908e22b2410d847116ea14b42f6817904e610cc32d8b17101514b62a6821b08e22dd40bc85ed0c8212bc299852c8a9b086c16184710a66)) (q (ReplayFast.packedGroup 6 0x159414f8b8109121a42016c009036a0a6435c848f0a3214cc2b78053005a00c402b8c110cba195c3018b071b0a2e14631857100aa10cc2a8854f04f20b5c1dc86c1005e16141098a7c805f128c0178031189e29cc34a4055805e00c413987050de6128c20d40098d72123c14c805500120f4c219843900b1002602a82990d72123c28c8533005e00c43418387001219ec20d8a7308661124339867f04f2154466186488013015434182990d72123c029800908e214b433f817b0cea02345d5438780aa1a0c35c848f09461a1433b81f7086610dc02cc2730cfd015635c848f00ae01644d585ed00aa129c359868508ba07dc21b82730e0901564d585ed053215bc35c8585034a123c28c85330ab2015c02c8cd7053e0154342845d1776195c5838273170a1c1202ac055005a00bc0188057083630a421982850d3209e44fe855112ae2b4c5498229070d17b60d282990d72123c25584910bda335c14f8afa8bdb26ac14c86b9091e146402b8059094e11742f682990d72123c1e9843904e61bca342c6ed0cf5123e14c86b90a461ad43428c110cae123c36446b58d721b3460086b48d9b1ae44d583b509220a6425581a50cbe195c30c8b07170a173438482bf170d1ae635c82990e3a14cc36686e50e4712cc5ab46918566159415586908e1b00dc5ec46f78e1a19fc34a81591a551076251841c8ddb26ac37b46a7892215b234fc13714210a666308c2f0d4e1a7c14f872718a2195c5b782990dd91a7e0438c61185e1a9c244869f05421a7c391805500ae0a1413c8acc8b330c3c59e42cb82260b2a1c3c649070e16623d3c65d0af915565fc85548e8f149c4c0471585fa2c52388c49116c9122605b821f1aa1116e020803d091211fc0fc42cf893232f2137c31f05ea09ba015c2cf02460b3c08882cf00e2144428980bf0056116c08e82ce88b71c4447b44579226115c46b402b8056100c20087b888af0e2418f42cf80e20b3c1f683eb12350b3e167809b00e224441ee898a859f0b3c18f8071114e0bd445d83df0ca50c5e22d831e859f01c408c88a680e3025c0498071116e227c16788a3014a04ac45242cf812e01c438a88b708ae22f4049889f03ca22ac18b88b508421e9c01e8747059d1e9e18f83fd07fe00bc379840911510b3e04b8071114a01c404b87150126227c0f4812f116101c604f80710e2a1e9c093895f03d20b544b740718e2a024c42282cf03c6233c4458071025e2312445c8cf0266230a167c093108a1c5423e848511a6137c0fc82cf0b0921160378b7f0e290c5e1ff8401062d115e1a184568e2b1c5464a8844910f0c8c2cb4883864e165a440cd0d0b2121fe1fe83ff087e10e437a47a5807e1e92422c09d012e22b2421c0df12a11e9e04f88d08f43264c47989828f2f0ffc3cb87a7086a10fc3d047a787fe1e9c3cb479f88fa0ff423a83ff08a6039c273445787fa0ffc26e8456863f0c7c3cf483b892e14845b144c3933a130c4c7421b8a42086a038c03f017601c23cfc79f12f10ece2848511007e010c1d947b9807a30ca3d2c0b916991e7e1ed897a80e3100c200802b00e11dee034807e811f023c0464003800601fa0adc1c102b51c5e0c081768e2b024c04e88ca8e27253c4ad894c886b10dc21a83b48e231c44095812d1185145e2638b490a2d1c464748137118d1c064be898d084224ba329c8b308b722e41c488a0885326744bd840912510fd6446891885e7220449f42a7890a144c44b419b868a039e0cd857a81cb0ff420187e28157021c05580e5133902ae07380ab0e2a0ff41ff819d08b20bcc1a282a719ba048c13742a7833a1c44153433d85421fb219ac2af054a1dea153c47d08ea0a9a179c3fd07fe067419a42a7810e139a073c40307fa02ac63080e705020a9c0b6823b02f21c52153c0ab18c2039c14080e507fa0ffc15382f3047a0cf422c8711067e0fd43b487ed10520a8c20ac8af12ba0d4c4af43f587fa0ffc1fa8923115e25744af83530e9206f449d8cdd12d10fd615282b10e7d0cf645e892712ce07043b482a50e7d0bce05580e505e6021c1ff8503067a116c4ce433d87fa0ffc19e824313390bce18f82f2866b0cfc22c431f87fa100418242f3810e09ba153cc6101ce121423a82bb03b509be46a88e681cf02ac0728715090a11d420a8c3111060af4073872d12cd046e4538905037a2402055c0ab0236021c208426d8a6a344a08dc0ab01ca1c54136811b1232136c48d411b82360b7c4aa84db12b109b638a820905e63394289850318c20af418c8251021a0314090884117a102ae179871507ea0824055826d020e3172136c5130a060af408b825081571c541fa80ab0412078c17980e5090a144c281824d052e039c396811b92ce136c4b440e787fa1da415387ae8157140c17985130e2a0fd4284826d01ca339413780e70416046c12680ab041221045c0833500ce267c18f872d0ed20a8c3f6431f863e23244b38923129a24b4466895f068a009c0c3814b02ee02544b0859b01c6161a08dc5130a06046c08b82510592222c15e43f58e2a11f423a808707da139a19ac7270d3e2ee45da42a78fda211415342f381ca1c5419a8c8d13220bca19ac71507fa100c19a8193041205b219ac5130a060cd412780e5090a0ff423a840307ea20ec27743f592aa250c16e8966866b039438a83fd0806) (ReplayFast.packedGroup 6 0x2764511813114f10196183830500ca33b2456ca3502722842455c0b71965193e24f864e9153147c45148a58a323152451c533194a154244fc2df05aa327c2a9453f893e14fa0b1c5d50b12058a3cfc79f05a60b4452c479f94ca0b7452e472f938e04f450841bd845e06f4397457788fa11d43cf84e0868b03cc5be4341868a0d042744563895e1852106c2c508d1082e105820d00cd083e107821100cd11a62b187dd0cd211a42bb45bf858a16fa327c4970429028e051807703d907ae327813503d5193e3278a4891332a2c44bc9eb025a2942447c12f15dd163e248858e83d704bc4e041df83be07ac245446185c62b520ddc28f08c206ea3cdc79b122d22366c78a8a9117306c536428f81ee0a3a290c4970a4107e624981f88e73034c39c425f8a26097a0b2c2b702c90d7604b835c8c2f149430b460d895218323cdc975025e23fa103ca0715ae08bc54f410382061e6a102c207040a019a409ca8b14a204ac518479b8f36204a393c7271511221e1be87649107044c25e48818696014a3efc7df14bd12ee25d8a6e90fb285c0998ab8908b024c04b89a08e3b1c7454247d185561f423adc9e3149e04dc51644bd897a1d6a3a7c74f108a270c0988a0c908b04b409589bc8ef71dec51e47278e4e27a216bc2d714b502fe2898511017d203e032880e80bf017c02d83c6901f01841e347df942a04ac51d447388ea12140ed443f88e635fa081c43f0872203a005c00b19f2040a3dcc72d05421f6c547873c8d231f7c6a4887c8323005c34841538322054c3dc43f5804a009c01189a282370fd408d821490370c7c0e988ad1276250c376891e8d23006c08140bf817e1a4240ac12b026629223dcc4030a291e9601c86448f3329844e78131142d1dee530812b142d1dae04d809113c51d864d9877b13c51d7e40d807f00d2277237bc03d0ded1d7667c80888eb7298455b82df15651d3e51b89c9026e284a38ec9e3026228b219dc9f70e3a26d2054c33b01511c460a2814700cd145e24885190a2d02a605487108a432eec2908c7c897b07ec3a74431897a10c23a9ca1b148204dc4e9474f979e0b8416e8a68829305240bb4745802a022239cc0af01951cce14080548e4f04c4517471d826227c2388ccf91a2d1c2601d88828d3f04ac47f4685839a029a2aacaa502fe2aca278c18d197506c611181b0894f0de425344dd8a320abc13c855519e50dce4e28a33026e283a147c1bb0d3e04ac4dd41bb946a1a7c4e34031806206ec342428b86f62fb45a941638556068424f84f10515058607e8b6f16420a3a022c5250ccd000e29685a70b4216dc0b18161008a000a0a8c15102d50d0e4d381bd14a5079e0128cd0815b02b426e834306e507260f3833f08262ca467b81c888e3085c150852508e11a7e096869e8e0b28fc4f9822f14711bde05180668de7149c58e8b12881b149c20646ed8382102410a450b88f611cc6714461941604c44e041ef83de2f1c24542158cfa1d8410a82bf0ea616fc3a243c98a6636321c6c2c701fa142a10ac75d0ebe19f43b085330a320f2439c8d99071a0b0c257846118fe1d6c10a8d2e879319f41e487608cfb132431045a98a3216a22adca3104b62b5a27cc21705420a2a1e4c4f90cd2162433e85330a321d4c66783c90ace1d3c1ba85490ab60abc39944f9970a05ec3ad435193fe08bc54a41f98956068410082c3054615cc0e284f90c6a0d420bdc4bd035a0b240bd8c5d1a7201d40fc46e588621c2a366c199032a074a364c0230132165a244c2a90911129e60484a68b7f32a425344ed843e0932253c66f18c619845b5857516da13b422f8b39108d07160d084ab040216fc0e24291869a014c6a6846505210ad61a58ccd172503060608277049d05a615a8d270352088424684a702d2354a361caa115361084546463b858a1c422adc2b70ab5189e31d862716951b0615782a50ed51ae665682310b6e169c296400980121e92153c009054d06c600481b082cb00240b246b58012267a359c00918711a660048bd2836700240d9469580122f42078c00901e11a460048b4c8043002401040678012019a342c9af037a2a5a2adc009054e1412263c03b098d14ae2ad852a847f009c11f4683893232c233fc5231029187e291861e81ff0d8c07f462f8a4e18ba33dc4991b0d186e24c8d448a5b034c296455f8562186a112c17d1a11033e11280ce818f02dc063452f816e30b2282c0b71841140605b855e849b02dc1264253816e094a127c0b7049d13fe05b852e84731404281850509fe08e233bc0b717f519d62518ce88ce714cc64145ed8f320c7a1f0c49307c114b605780c2898f027c443429986a60a62247ca6f05b22b32244c5890baa085c6518465051511c629d80c884bf0024242825e88bb289c1ad8a2a870f04d409989ba8707010c01e8a83138e0d6c53f4251816e09421aec02311010c66299853910d50a6604b8cfc81ff0d24256835c80b3009c6344057859212e40d681f280ab002401f898680a7148c5f44031956e26b40e08a90805f12ac263402d89562d42004c02d05321ae4247802f0a5a195c5838571001210cc13986c280130a6435c848f0a6600bc32b8b070aea0afc32e86030cbe191c01685190a5a0fe400481b50ab203fc2a8854f04ee0e0c32182151a5e0c6437b402f8d72002424f848f0a32)))) (q (q (q (ReplayFast.packedGroup 6 0x54e00485148277127c24e874882372cec32b8b071b0a18c4429410380b60232073c891061e2172072c4b9195d031629a827b087a154205fc4ab05121a9a055c89d104a0d2c1e6858b052619bc3f48b8502f62242051c80d06c620e2048c00901450216299855080f701ec0f58a350276271a03dc1eb14f101c66a7889c80d301f4048406385460712015c0b702c900260048043007e1424288802b076e1534457402b801215ec021803f00a20ff41ed83d707b215dc1d9802b0d561e8443f85ed0df900ae1d9857b008600fc1fe83ff0dae1be438384350f4100a60ce823c801300241f583d913310026014847d00120f9c18f83fd08ea0ffc015819b09c226744c788bf0bda0d4c081402b805211f400483e707d211d464b88d308220ffc1fe80848053048c00483e708fa11d4093802907fa100c316851304a6066c27083450f2d00a600483e7024e0fa4469400980120fbc08c826e801300ac014810f024a01ec195831f0012018c4218071036a2eb4062869503ca0d740348911114e240c04d83530f4901a603d8029024a043c015800900c601a4038c51301ca093414d4069975a0314464869480c70c7c17a85090a2625b4076819916fa11cc062869503ca07a437b818904ea0d1c68786ed032a0c7c17a83fd082a233c20486af065900261fe83ff19ba018c00487b111a1018e07383ff07fa337403180c50d2a18840f480ab00d20b14485406982e225a2015c029024a01ec242847503b2043c14d802b00d225b440e406988ea11f4272848503b20c7c17a83fd1036046c17084828057121423a81d90a1211f4288851307fa0ffc201845309de139c12683db04860ce41d6825d11a21f7c1708914805301ec03882a7063e144c014824f175a00aa014c07b00e20a9c0a980bf04de0f6c0148179063e0a14015c72d11a900a640f832b063e00a4284847d0a220ffc20085850b02096c0f481e300560ec43668963063a0eac3e6870112fe06cc034828508a901a60da8bad044e01a20d9c6090b220f0421e8726817f0ff41ff845302f202fa034c6530366228403488c083671674329807f114105c616a897682a7121423a81d90a260ff42018153049e05c439681bc82a7121423a81d908fa02fc27286d50f72120a05fc51307fa100c2778253186101c605f87f3022601ec28983fd07fe09bc1ed8cdd02a6094414a8209057a097c0f1835d036601c422b41b3863e0ff401c8933125624741d2893080e301c440f832b063e00a42c888e50b3a0c5c1c48989053223ea0a9c0bf00f6044c13783db0366160c0558153058a25ca0a9c5090a22144c287850302a506ce284847d0a22144c28785030b0a16040a9c25b03d206ca05fc11300f602fc1ed815308ae0c7c17a823b05e5054e18f82f50df6054c12c887105b60bca0a9c47d090a07cc18f82f50df6096c40a40bf88fa0ff423a83ff09ce130c042c45302a610a203dc32b024e048c08888410a260ff4201862d04a60a9c03d80a10e5a204203dc51307fa100c3168253054e0c7c0da8085017e35e4490879d0e26078c03d86c105fa1dca420c12702460444153851307fa100c42080a110221ee439684ef0daa093a420c48508ea02140ea80bf165e207423e848519b5204648488f9025a2332241c31f05ea0ff41ff84150812259c081c103102101ee467890900e2232a004c483090a0024420807a898711f41fe847507fe139c22984c313b60ed2457c3ab0d551e7618f83fd0f060bf43ce41bd8a26093c5d6831f05ea24ec46f8923115e10540de894c8ddb0c7c1fe899711761bb44924409863e248c204896686bb0d740c6818312550d764aa818112650cb618f8967115e23e4196835c8e271c4c485890705a22422469c8d3123510a6242847503ae0c7c17a83fd085123260f4871284770c7c1718cd911b90656239831f07fa23220a9c31f05ea1424288850f07fa140c0ca823b02a523564b0838911bd234e4a382e112d11b5618f82f508ea100c0ca8c368d570c7c1fe86ab05fa1b5214dc4850a260a6c598872d11a3242447c812b11d91cb63968c851911233e48480e112c1232e491823f125921c618f82f511c1194e18f82f50002194a3dcc51304a612141fe847503aa1cb464487b905c2115a421c8711086244a195c31f06520cac4c4481f91c6207a464c9011212229c376891890e3038c07089068d9b00e401b88ea885310a443882148af70144027857a8bfb0d6c2fe45558d9a1552463ca09026226fa462c4e91932139a138c54904e1230e2998cc10aa5216e0c187088f2f33c442d879688f711ec5d748bd815e1c321e0c32f078122e645c8b528b3314f42cc455d834215746b345fd864617f2449c53d0a6e224a15ac0f7056922e62c5866f0ae122de28c854e859f149c16748b59776159424f82148a2f10e428b440d82aa1032212c433084922b628c8cc918b111fe25c82091a610d461a88aca88f311e423f84e08f3f22b43cf8a78902b205447e46cd8302062c5514091908a02444e442858a26039412941d38d9a074c12082848a431144227806685f7110417d8520911f223c54541ed978e13640f648ad8f3e22b2459c21f049d205609588ee83bb077400c8d028f3f22cc40a8a0a887f10fc68e448188f6120427242d78f3e29ac16b8a62916704bc0958a22916304b409589b8860b) (ReplayFast.packedGroup 6 0x1c5a037c22f00c316b439c403982fa272c1c48c8b13b900de0c0870c80630e24010c3e513cd0066118852c8007000c1ee8ac48007298409f80190ef6043c09f80190ef61e6456280a5000613a4142400393f6006450b80df158a04fc3cc877b00ea023c01c80a5157e008401b80030b2e169c29680610226027a001c019142e01bc030813f0f322b143bd80a5157e008403a808f10fa037c08980b9158e2adc4fd80af135a25244a280cd0186169c0408353019e2aec5488031067e0c1c2028002810316842f3808306ce0db404081b9095a01b42d940cf86a6322c55d40cd813e2b1c05cc18303e22a8a04fcab713f608c454882271a02322c53e406f803204fc64a879880c3006409f88830ef500e6012802313f6042c4d64021865e0c8c1948ac3157a2aec1ce8bfc80332b1411c801907460ea40108a3d027e252c1ec80a309d2044c06681d919f612f2010c23900320e9c55e83a907460e4c4a5812d025e273c55c825b1566018401089fb03b22cc2010cac301be00e4010406183e2155201cc09f004a0c9401d84c70c16169c13c80b080330064010c3d9157d006605c80d101d2008400c810300dd008605c80d100b6008455c812f026a28f45e689ce804308e4561832f013e02e406880e9156609744fd802500c200fc06f82671546155401c85930b2a165c2dd859f0b4e0084037c9cf025a054a010c9fb01be008400b806f00ea26b451e8cd301b602c40da8a91044e05aa010c149004102e605d80b9019e18841ea423987ae2b120a9ca3d027e220a06fc94b01c2037c06a80d915862acc50b89fb01720974130825704720e6c0a942658ed61d843b5875e83eb11744dd41dd90120e3441241d789721ad410584e6839f014468d41c585821f5a0d7c87b0f5e0a343f64107853a041c14b419d98c21f520cbc30b087631d20cacd4118e61eda0b8c49f17ba170c0e14161807e2f12092c12504a1046e15286a6817b12a428b408d900202343d982a50ffe046c05e808d0f66017c40182c119e6195c0b8837502c21fda08dc0bd092e124424f87f90ffa18dc3a040bd8fde1df404687b3042e0aa43fb80fd0521023602f8803011a1ff42c180bc811b1fbc248861f0fed022628c853317d5017e02f87b3054a017c3d98b170fed017e04487f91ab2017c5dd408981120ac4157874102d21df2044c7ff0112356c3a040898a32127c5d9817b0ff5017e32b8b07058a2dac3f7401b8c42006c05183d718c22a2c02f8089011a03dc2c78523023502365458a51111e04bc09580bf05be156a044ca8b07720ed429185330112044c44f8ae481130ed4299852315160ee45288813111e04bc1328267114a31fc5828af9155a127445b84211031017e02f82a515ca3144089865d0cae294430385db0256215c17b887880370f5400d4073893a088411d81690efd017e3eb8c270f81015623d81f4803712e400d83f700aa017c2528179041206940888c9503ea312c133828880bf015400d8c6107ee0dc402f810f00e61cb45724073843e093c06382810d69017e25c805f04ba04a403980a1011201ec0d7825b04ce22cc0fa872d12ca062202fc4b90f3e06ec14481e9011a11dc2518019002a13fc1c081950979015600d8c6109720fdc1b78371024a044c09381dd094a0e8410481a503ae065c144805500be067413381c5039d0a263cf81bb038a23c434f891683bb0af444c821f016e12e41fb836f06e22f1c0ee808d160a006400b8015035e0c04409873301a20944030816d0946105c0b2865500bf245c4a982e31281006e63083e507ae006c23f84b9101e017c1448293021e33d40c8888b0e5a087c12980c704be05b2149c1bb04ba34f43a28128851311fc02f80a1179a0234094801504ba34fc10f8288803711fc0928113057a087c23f84b900be0a240758d3d078e097c00d801506821f8c046807b04b60942144c1bb0972203c3cf81e909d20d044628c491a8d0a161eb80a284eb044c0dd426f861e0a2a12fc4a30a42138212ac2af05621cc2121c2af0efd08f615887368477127424b8804833b06745e38b908443127c24e874283df0aec62140a3814613240f741f3856e14ba0f7c621014502ae15282af0ee9028e05580a310e6202c249887b09560b1443b826917b619b4433861918c21f540fc8b8d0eae1e4c0d282bb1731077e3fb81f71099028e05180ab03be201c60082c518dd077e05180ab18c2148c59d8657160e36142e682c70fa5028e04380ab18c21f5c4068c010cbe186424e887505820a9443c80a307ee0d84306886f04e610cc262883881472034600865f0c3217e42fa83d9014620e45428afd15da2b84256834907c22de41af846107120494098825b13dd066e15b819a8157318405581df03da0de416281eb19c21f920f5c1eb16e1077e0f78379058a33840ef87ba83df0d2c16287dc83db34143df40ab98c207b444d88290fda0de407e833306fa0a3430887690f5e17bc15d821f015614741cc8c43111107b6613882316b61f02029c0fd0a46085c154856500a6195c237840a83d7162c33785cc83c70924444419b816e08840cd86b306ea0ad20efc4ab1b11002600481ec83b3002445541c98012077a0e2c00903dd06f600481c88367002456e419d8012188a0cdc0090a0906560048254831300242684171801214020b2c0090915)) (q (ReplayFast.packedGroup 6 0x126191809501a601242fe85230b92199c188408f80aa1b3a026c03d001a010c01f804c80ab001402f8043007a00fc006800b027a01366c88a2880172bb41ad8aea800b0154367800500aa1cac02f803d008617742bc8b5d007a0034026804b008600fc027805100161d6c1ad8a29026e293202ac00501061b44392805f007a0afc020808f027e12e423f80550d1e07ec2af82b116d1023e01e80431502003401f871d02620d6c514408380be1882040c6e10d6e2d1c5c285750a621b9203ac7210db21f64370400580be00f400682bf009e01440418b6b0cda19a43148005013e020437f807508b202bc38740818b12191c02f82bf009e0144047808100ea1162040c5890086010421786f517760a7c69682c90101023e28c86290ab2017c01e800d008601040278051083e116405780a9016a2bd41ac808f116a010c0208011009e193c0b6821507e206dc36140b586b6108455540a9815231d2057c437084602a61ad8b00813f02a43904005857e2dac336862900be0014390809f0a3a02ba04fc05f0a821c3c2518041007e09dc13c869d043e09c404f85d30db5001602f8541057e2dac3348589000a1c2c28c80af04ee157c13c8681038e1a5a057c4a30966228c21984b909c1001600280a9857e2dac334858900be11fc2b48686800b128c15f8b6b0cd2162433586030cda18a402f8519000a12cc4518433013d001602f862b057e065c29c84a30a82101401e800d007e027c219862718ea22dc302835b061a038c5168d8d01522a746388af3000a17a460082fe800b16ac2cd8005019502a667585b90449027e021804109d224dc23c81c8811f017c23f4083857e1b2c3678c630cd216242af847f0cf102063e88680805b15cc31a802c80bf0f6c25f8083013e0204047805f07ce058202fc6dd0bca017a047c0830102010c01e803f03ea023c043409f8102010c01e803f0e5607d41bc809f011e1b6a04fc03d008600fc0fa834d02c20fcc39083830ae204ac307408f869a010c01e803f16960dec3348b59079e0a3c09b83f313bd020e37480810de200f4021803f01060fcc1d78af70da60eec3704083807a010c01f81f5070604cc5b586690b12300435640818d9e1afc3688c170d9501d60218041096a3492037c4b30a7d01a61728b67161d0186092824c808f0cd419e4039866a1eba01ac7ab0f2200d46238776806b1e443d580390f5a2a1c01a4039807218cc16580399aca0ed401c85830f5900e63c085bf0f2100de32c86690b1215b201acb8502f61e8a018cc5d0f7d008650f812b14d9006624e8880801b006400689d7007e044c3a74019801a047c4eb400d801a272408e800d139204644d0804313c201044e6803f137a00444db802113960064018816f13da10846918697055e1c3a018c01300a20c0c4db803f137a089c29685a70bfe01044e68021139600dc4e9823701a600344e4829f008627840278035080a123420989ed0306108419386c9088a000c2608b4e8043070435c401993ba00344e4838907d2279a006c04313c201044e68011009e003400c89cb02d62ec40da840500622684422800f136e073c4ee82eb00c2060c02389ed06a6278c01c802080c3010c4f089dd064206d401f89bd01aa00d43228353071200844f14031801a00644e5804f002205ac0e682e100050066006803f137a035402189e100822734026804f004e05f401889dd00c2003c4db86b9003206d42d380a9098e278a030c041139a003401f89bd1342070435c8074806301044e6817d004e00fc4de80d50086278401a83210062268442281c10b221ae42ce89b719aa043c4e14031806226dc006800e806301044e6803f137a0134025804f00a201a2006c041139a00fc4de804d0096013c0288061136e00c4422809d000600344e580698d7206d43ae400d801a1a12018c227007e26f403089b70a5a169c2f585a10b4a009406a829f006e274c02189e100822734026804b0026013c028803510b627b403489cb046e01bc2c8818f13ba0bac0408405091a0bfc01889e30eba0d4c4d04081808227340bf80030022013c0b6862d036a268468f826480df010c4f080130642020a034c227007e26f403089b70a5a169c2db802501aa010c4f08041139a0134027803502fa052c0ad815f098e165c4d0840513c60c8466f89dc80c3089c01f89bd01aa00dc4e9804313c201044e6801300a209044e5806900c226840e0823f06420c044ee4061807e04fc0304069827e00fc422806182161d3a01bc03f137a0204047803700c226da01bc09f1342008c040804313c2004c05789c900d200dc193832113da27740c78cff1396101403740378102010401f89cd137a035c01b80b505be270c08689d6815f26840408041007e27340c089bd01ae00d408289c3016a27ac06585ab07c60f7c4f189e7065e326a04fc1150242027c4e4408f8022013c113808f139605ac05781d1039a275c16e8002815f013c1138011011e272c0b58081008200fc4e68181137a035c02189e1006a268401180af136e1ce411685af13ae072c00180990d921c2419089ed02de2772057c227001d027e16f89d6811f00fc117822b136e275c08b810d0e9d020e0c789dc810300fc4de804313c20e544f383930a9901d600789b680df01044e6814b007e26f403789b7001e089c67585b10b36) (ReplayFast.packedGroup 6 0xfec251882916e2184430185ef0c2602dc23388610a9200ac04940598a3a21ec5b886110bde184c2fa83790e522f040f1801911121104221822707f212643e282fd06fe0194317868318ca152c1b2864300b2079c0a680b306fa0872049c7ed17ce11fc3b4407380620f6c1ee83d70146024c2918073012e309c3fa861f10562d4c09d88170b1619842b385a9055e1f040b48784812f309c4134093896e006a039c03107ba0f5c05183d907b6006c25b8549101a20e424e8c010692197c32b86470bea01cc00e80931af60a1c23f82bc81270d2415d82b70eb21f5c2ae8d6b10de2e9c2a084330cb621a2039c29f05620abc15287590f2a1f5c2528169035235b2018c0310126148c04a86690b12159c59c8b93101216a415780730f6902563db8ad0812700c440583dd07ae028c1ec83db106e318423f808f8faa014c3ab403187ba0f5c05183d907b608340188533104a023c23f88868063303c3348b59187e03dc07e8c0d0061023e63087e881070af4396801c81030b0c69a40758a3615fa032c52700e900ee07681d28033222400c887a804b287c522813915b1007600e8095012629ba00ec08115c6020c56f832500762804047801d1442034c012809514de12ec0998adb03d2000c03288bc812b0f74572408380760204041408f81022b8c00e8a21072a2b7c01d808385da2792040c3d715c901960bf808e80772b941ee8a6f003a2884087812b148d007657283dd00762b7c04a801d17fa09744f2401d80762b7c19b8095003a33ba01dca6f007632745238065159a04b409789d715b607a4171800280cb00ec64e8a47010229ba01dc09504ba2b8c1928a6f0076025404980650796291c040c12f04b62b6a032c9e500ca2b340c3808280cb2b8c50089e5159a009453780e10b2e164c2e885c7091e2b6c131824f012e09fc5db8065191610145738081088d025e13c83bb00361e3204aca6f073e0e9c56f8095012e2b3404d82e3156e2b34500802500762b8c53789e501460f64260812915c22f544eb835b17461934041c083152d026e5378c9513ae04440968a46812f29bc04b825b15b604d404d409794de0254094825b0176025c56d813513ad025e5c08d928127025c04989af013732544eb4095874625ac0288b30811f07c45534083959a25ac0c0818b031a2a9c55b81bd15cd020626080a280ff10cc18a406b895612b44254067895218e2029c2c303420a8c2504047855e36345fc8b0e8073011c01c401980d6019c1bc807f069600640d482b900a62d4c17e8613010617d455883e1094a226a029c06b003201fc1bc806704462fd407b8b130106212a00cc07f00ce01ac02987ed01021a940da86a90031020e17e85290c2618442c586470bde1984633839104622d7a029c08100ce14a4047840700a6195c0418ca11051023e02980670c3a319c41482a916ed014e03384191052125c0294083851a019a035c06b00ff020421982730d3501ae0408067010601ac1fc8b130c361bcc30885ef00fe18ba035c08300ce02043e282fd06f212641a5852907f201ac1ab85f30bde18bc1c5807f845214ac2a5876680d71a2c34682fd09320d2c03583550bae17c2035c06b02ae14a4198809b00fe167c2ca80750bae180200cc2fd09320d2c29482af0aca006432f865d0c8e17d42f78c6706ae345403a815700d60cc404d8b9e8107019c0ac87c48103092403385291052125c04082af104e159413c865d0c2e180c27b8d8c8103019c414849701020e2410d408189ba209a033c0670f0901d61bc82fd0c5e03741c5406796e2162c3308c1d0f5d009e013805080bf0d3c0b240558502059c27640518a920762016c4ab0059013e15581a102e1001600281d6809b00140cd404b800a097a00dc00500350126002820a808b00141074043800a0812020c0050e2100fe00281b0807b001433a402b800a00aa019c0050d69009e0028698802700140784011800a2caa007c00500cd00361a78188800b0034002800f07da00f401f81ba801b0034007c3d9000900360848005007a00fc005c3eb1119001602f80050106002c006800f0d7a309c378400f80860104008800f0862348c2a2843307a601d2008c5230c75003e35886df0bca1b12006c00b001a1cac35d86e9002207ec0074011808200f4592870f17c21b3a007c0430d9e2de431a8b07170a2c14387400d8016012c027821300060804344400b8e321b1c38d83b50ae219a42ea8589009a00f40068043058a04dc0058c5705921a8a002c05f000a015400780110da2116c28581b305861a82007c05f000a003c008c5431751003e02a86d100aa0014260805f0086004c01e803f00a200345128aed15d60c8c0078a050092027c1808ae8801f003c113800500be2bb40218aeb064600f4006809500822aa401f8a25011e01542608033004a034c29685a70bce216c2cb836915e205fc24e8003114a1334040400f800a017c576804315d60c8c01e800d012a0104554803f144a023c02a84c10066004402780270a82003c502802501a601141b485fd0bf605fc0be859d00062a64685816b039a26c2022cc030dbe01143494049812a0da42fd859d026e342c525810b1361009e009805117622a64013830315d1009e0208aa902fa009c0218aeb007a003401f8a2500660bac024800f1409027e1a981231361))) (q (q (ReplayFast.packedGroup 6 0x2ca086c36f0165042e27280b2820f13a405940bd8abe02f2082c00317650366001883a81af14ec44940d58446041a05cc2c701b102ce05c867d020a02cc32c86690b12035205cc67d01720414059820d10a102e605c80d7020b21d4059800307a2314205cc0b3000608346cb80b881ab0384059c2950166355c3f2862111360b0c1da853310e634d441040b38c421ea41da887311360b143db86690baa32d463087e4813b29b44ea813515b10266299853b014501464458a19045a0cea01fca1f15b204cc536403b966e1f52000c00100760b4c032403b80020b1404e40318a8e10aa000c00100ca19f4170803115b100065358001020629ec0bc8294800300ec52e8a7b052a05e411389a5013206fc001867d0eca27d453d82950982269442c876907ce0fac29980d50eae29d460280010bf60daa01dca5d134a06fc059803b020619f400187690eca243413b803f0e7a06543a8805106ea33843ab403f816e0a5c01f81950ea1040e5c0872c8203079413540f1868a01ca076c11f003503a6001801c81c70dcc45888c6815719f4055804f058a038432b8b0716d61d2a070c00318a102ae33e820d0155032e15b801c8157000c628865716de2d4c3a640678cc619c458c40039ab2000a021c2111735000e152867d000601a424e87c7093a229401ccc27009d000e152852305a20b4c055867d00720a7c06380e30086000c16280868087082402180e10922032c03383d3161a0ce43f040e3858a1faa070c2c50fcd02ae33e82a505621cfc39d8c1701b900e601c82a5055e02ac3b684910c3e1dc201cc2af006a038401c82a5055e305c3b840e1854a0abc3b884b70ede03845c1806881c3146401a40c1877635041bb80c1071d037e17c80c11a810366244866905522c8c5c48b18817b0acc01a40a381461f3c42e82a5182a214a051c07f10be2174162846910a501fe03f84c916b901fe28682cd186901a63da87bf0cfa08343e0404f810e028c43d80e30fae0a940348795003a0aec3ac804f03f612e443c80bd09c6358c2518869086e01fa05ec0690f2a21ec07187d7054a007415d875910f2157c32e86030a32013c0fd821f014610cc03f8869189e21bc29a854f0aa20ee413b82e3017a31c41288121022e18f205ec87b01c61f5c152801d014601a43ca80b7083a091406f89f880ff21ec0fb880c809f02f443780690f2a087c43c80a301c61f5c0348795016e21ec28c855f0a6a013c32e81550c06036413b8bf70aa201fc43440d990f6146407187d7009e055403480610f2902f607187d7034221ec24f80690f2a087c05182a50afa197c32e85c10c06070c0aa806104ee0a0c43c8d410006215c1898048814721ec07187d7054a01a43ca88750922021c08d801d0cbe0aec30c87590402028c43782730866103c41c40a390f6038c3eb80690f2a21d41528087003a0aec3ac8201017a21e2034c0e10eb201a415c887b055e0276043801c80d321ec157852501d2067c232846b00d221d4216865f0cba198c30c86030b1a21e413c862510de358c5c38433057e137417383b9027e028a034c4c10fae03a40d18465042e038443d82af0a4a1bac377887904f233cc32e86630b9616346b08235101a03b403482e7013a061406c82030b7a17142da82fb02b903b63eb80e901c21d6443c887b055e1194679865d04f2085c2368bc1057e25c41c28d6a81d31f5c43d82af0a4a071427c86650cc6159a070c0e10cae2c8407185cf0fad038e5c082b902f621bc15b879501d221ec3ac829f01c6172c3d340e990f621a4136887881c72e0415b87950572038c43d82af10ea1d641008879017a05ec43740e38eb221ec25188790abe197430180e3094606cc62e8c4f020221bc29a82ef1b063632071c75910f621e42af865d0c0609e41578525044e05540a7823309ee363421984b903662eac5e3870281c30acc43d40df90f6047c084801d054a0ac415787d70eb2349c3ca409790f2025c44e40dd854a08f206dc2bb1a86094a010c0211489035e2648bbe8193149410b80c880eb01d425785730c9102d6257883081670b5c05980b505b20b8c55a40d581b2037453b40d38f7a077441340d189e229c2033c5350872019a066c2c503d5032e21984391619030e13c88a8811b2c242ba406580ca0f6c001406581a2019404683e70005023600180c3010e2b04046882510ba14ec606408d8a660eec606808c81870834043406581a2032c061800307ce021c069852300ca14ec56083bb019a2022032c2c500c9034e42a8d3710ed034606580030a920344043820d06f233840698c610f91034e5aa8c2a81a30fac043894101a621dc40580d1185619b432380d50eae014c0ce40d5894a202c25c8c6109ca1f542198b8d0cb61e4c178886681a7025429186690b122e4c6288b39183a201412182f10441034641b88350fe2033e2918533019b0b1461e40cb852a000a061c4c9000502ee29e826e817330ac41940b584ee0a7c16f82d681670b5c53282d505b62aba057ca7905a2299a054cbc70365027e6558bfe813709e43c54093894a076a039c05907ed0196429851910ae023424e8b65109e313c139843303bd016633e803180e600c442583db07ae0f74051889d0a3a21ec4148b710c220de45e083d900b2150444a8b1b00ca1ebc10b8c610fd901962a088950962) (ReplayFast.packedGroup 6 0x17541cb84fb0432000443680c500e2165c2c885870b4e001c2cd80b102ee109c17583908003008c0af827310ce10cc24d840d000101d603a801880c7019402b801910ee03dc62e8757007602dc113806300eb12cc41b406380461f540d080190586147429986e70dc62d142b985e3118619a4300864904f609f42ea854f072e10cc27d827310da01d421d806302de0bd41c780b10b4e165c038c14303fe0ba2037c2c50031010e01182bb004e010a032c05700ca01bc3348b59048e30fa037c46300f1019600c837919c21fa445c87c880af021c1068023009e015c1628065043e031c0378055007a00cc43280d9018221aa037c0571aae00a202bc51900de02ac0328b8101ba015a037c02300ca031c28c804f0242015408d8167034a019c11d803303aa010c0728155029615ac082886280cb021c10682bb01560adc14f80290a32015e5ee8657160e013c02b806500461464299849f0c2a057c0184057809e015c032cc2b0f85015e28c8533093e18540378031105e015c1394061809e15c463182c30f8500a602787d30eaa01bc41a40018046000415b82bb00ae00642028149026204e4219852700c209dc01483ef00ca049c033816507ea126403e8533013e01c4161819480fb008c00c871f10ee1fa43b2805305fa0d2c1bc834303fa0b3c5d1874680e30064219807080f300646318b6b108d018610f80608003355c0118057003210140a48131027210cc0b282c500ce087c276827704a60fbc03280db0246043c03c876518ee000417e834304b628740958a4280f3019c00c807185fa320202bc43303ee019a018c4b3016900ae32b8b07181d006607f80cd003200ac07180670a3a0de4199837d029a18440b1821f0bde07ba015c067004600ac00c811d019a04bc0b081ad02f63174164807901a603dc29a8b130c2603441778d390c5212c4212841a8057008c01880e90a92006408e802b1ab6053c62e815b17aa015a00cc03101d2033465f801900ce01c403e8d5701c501f6011837d01fa058c30d82bb004e05540494071997e0334033807d0cf610cc21b827301a500c61c9807101fe14dc066806706fe32fc068802301760a2c0698309024a056401840c181ca0694021814a808b049415d866b0cee17bc30184330182057442a81710089058e33e8196813719f404d40978cfa025a027c67d009d006633e8018829b19f40d740718cfa01c206bc67d01ad050633e878e825319f43e5411f8cfa0f5207fc67d113903a633e886081c719f43f640d38cfa2252068c67d1095033633e887a819719f43c540bf84b202ca044c227010501b608f827480d72d7c59a8b7a8073063467a807a805f0af439680e30251008e011800300720b1405f402380d600bc3ea803900461e4c5c6887680d7019c066803880c7219c58b87da805b00d415087e8804700e40118d5b005a0b142558b6d0cd22d643f4884709fa21da017cd5b004500b60118039058a0aec6b2801d00c609dc16e82690cda186401682bb043e2f945f9802e80c700e416282690cd6180c031851d0109018e011802d886609cc0a640238046355c031802d004600e416287350eca09e428f817b0ce610e43b1406380c60a7c5c0802280c7008c6b280cb031100b601180ab1aca062415b80e8804700e41628023005a07ac033402d858a1f5400180890fa5008e162802301561d5c07e84a680470b142558201092a14fc016857300c607e415181a10bc218d40118b17196e0ba41728b430dce01b40a0814301a100e633e8067007201ac0338363109501fe15d80c680d7013c03f806700d6124c1a58c1f01ee2c4c30985f50c320d5417e888902d21da46c5884a80ff19f4069807f01fe1f2c248861f009d03fe0698c47009d034e035807f9ab601fc0cf80aa80ff01fc0438d5b03121da2035c67d00d619f43f6806710f60ccc30985f50bf2212c1b183e10d0603fc17a888906122c1444a83fb17ce1da461481ae80d30d241a5883680cf01a4033867d105101a633e8067101a038432b8b6f01a6194403440d38cfa019c623880c80cf318403480d3071a01a406980b9058e000c0338665109219a42c48163177602ac0ce877f02ce20120cecb0301a715bc63080d3033a1e0c5c68068833b0674405419f9aca06220cecd5703d902860508128833704f404840e384ba038a013c4870356069c013419781561da2025c5a300950536219824b0d21052e0a6814b001d065603482fd0fb504de4da813713e104ee09d80a8831f08b4567418d860a0e1c397418b93a208b44da4189836a31840414187893a1592059c5570165003600680b28087010c05940e581ca02ca049c093016502a605480b2830b36040594005800a02ca025c04b0165002600480b2830710fc0594181890202ca0bfcb8f0165012602480b2808b0114059417d988a02ca02bc057016505e631f80b282e30c4c059416f882e02ca0b6c3a10165059e31b80b282cb32e40594161836602ca01ec03d0165057e62780b2806700cc059415d9a3a02ca0adcbab0165056622480b282af11440594153889e02ca0a6c44d0165052e22580b28293136c059413f89b202ca09ec4d7016504ee26a80b28273134c0594133899e02ca098c4cb016504be25c80b2824b12d40594121894a02ca08ec4a30165046e10480b2822f137c059411586e2)) (q (ReplayFast.packedGroup 6 0x4033849d000600d4628865716de00245b8804e80130b14452400180ce0064162800700d201e433686470bea00f441b800500461e4c00c800100121f54029875702420aec0138bd70086219c0a9824a801300146ab8792800f008c003804f01320b142ba866b0c0e002442a8877077606144368599106d0026003804f01320b142ba86690b120382003c00d184e019a000c00701de03cc00481f30016019c0008019001e023c41b400f800e0f14000800d80ce006404c806f1a69002600280670002001c1e2801901320022005c00500ce001c1e28001003202646ad807f0f2602043bc40018016001c00083c5028a006a005c0050006001c1e283b9006a148c005804f028214dc628865d0cae180c5b7855316a6026a005c067000a001c01a85330a46000c1dc849d161e195c4568b07086600340a28007078a006a003c005000e00d40058067019e0014003800b00ce1274027861f01950036299803b0156356c1398571000a1db42b18786801700140038033006900263c487230f25001e0118145050603d4063800100e6047c5e1899b1516044c09f8091112d00160118067000a00240058107000e14945c98657160e31840728003000e17dc00380610051002e0118227000a0fac630802080130024011811b07de318404440098016003c1138b31001a00240f4802d044e004463082bc802301640c589d48013089c5988059001e002403d811303160272004c059001215846ca879a8013008c1138b31000a00240728c611b2a0af4050400d8016003c1138b3100b2022c006807b022602740578135031e280a006c059044e00b40068561190e0af44b2400d80460014005826702fa00b415f8067044e2cc402c8011001e004c096801500e600341034015800e149424e8b930cae2dbc589804f063230ea009c023005a089c0098073027a04cc52a81931a42054400f801700bd004e016822714aa003601181931a42054400f801700190046011800b01d600441e180488023002c075822718be34f400a805916fe00e401682c9014e00ba007c2271af1002e01180110016003c1138b7d028a004c12c802d02b60af439680591115004e02c818c8023008c008800501ca002c00781e90022089c00982bd0e5a01640128109007d004e01181e103d2089c2b080d5033603c2008c023001e002c0cc8227022a043409f8013014a02a408d82bd0021004e011800b001e0434009811700b22232005c031003a00140158059001500c6011800f003a00140c08023017e05fa00ec00f044e31e45e68023000a00c411380e518ba0af4396802b003900c605283eb004631740028227004305b4041401d80b20082008c01100820282007c023001e0014113801d00b200c40898111014a060c081810f0226089c5e6805d18c206440b5835080630014007801d0056089c02c879f006200dc16482bc806f040c0104031804603941f5816c803b07a4080400f803a0fb41f7800e805b008c08d400f805a003c02c806d021204643a983510e0a08b409b400f80460014113816d004605140a38193001e012c0b9402d800a0074015c02307da0fbc083401d80b201b40dd810f00a1001601880970062089c0028539003a21dc448817b0fd200b458b401d8046001429c8031086600746ad82c501560acc32f86570c8e2c1c6298b6b107e056441e401d8062083405c87d2800b00c4002801d00562c443e9402b8006032200ecd5b015600ac1594005804600c400e8433000e211c6b9866d0cd6191c31480371ab61d946298885023a054c0ab8159008222442ef8175000a05840d6805b078a01dc03980ad016500de43b82270fd200b410b82c309e614aa018c433006200641e48649160e0b146318018806309e42198003008a013c21980670006011c27a806a803b00c4219801d003220b425980c3014500760018031086600740518279008a021a00ec00301da0072018c393006e00c400d8433003214ec16280550aea2c7c4238b5310ed00c60118393023e019c01b8227028a051c67d814b15ae0c6c06b827915f200c407388468063149424e8b830006013c01884ea806f10cc1138067000e1494043853b1706015c24e8b83006d015e23880470fa500de6ad804f04aa00da02ac7b718e60f22021c04300aa003a022c519010a228c325845f198900ee2998007000200ac05e400780020114003803380761e4a003c04500ce001c6ad805700661d5a02bc007008a019c011812f00320b1415682790a66318c046866d0cd607ec323860302f20f2409d84330216303438a811d10cd01160338877007b00641628be300f1001e00387d50fd200ee033803398320062003c01900020b0c00380350f2614cc00c8d3500cd001e00c8b8d0542006458b88768003015c03280330eae001c6ab80190faa0b0c61285d90cca191c338800116c221b2019c02300ae006403288770a660aec6ad87d5043e015406382c3007a219c03a8b450cda19ac32385ef0c06037c42a8043001e05c4436864100cd001e011806500ae21dc28e80190a6603dc10f8c5d0faa0b0c00382bb00aa00f4063803310ce019c283849905fa21b402280751689001e02b801900ca21dc07b8c5d0faa0b0c28e85330dce1b8c113803b0eae068403183bd077e03ec07c8075168a15cc2f1866d0cd2187430086490c52) (ReplayFast.packedGroup 1 0x40018067093a0014106856d0cae2c1c04a4005800a001c00080670a92013c0018523030e195c2ed849d009a19fc0944005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18043 : (runProg 6 (evenMask 217) (s18043,get4 s18043 0) p18043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h87 h91 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18043 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5678 u102 102) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1197 32),(R Z7136 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3707⟩,⟨⟨(R Z250 u14 14),(R Z5858 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1422 91),(R Z7473 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u117 Z2745 117),Z4172⟩,⟨⟨(R u78 Z633 78),Z6294,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7842 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u121 Z2931 121),Z4690⟩,⟨⟨(R u4 Z978 4),(R Z6642 u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2131 u106 106) u109 109),Z3263,(R (R Z5360 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5703 u102 102) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1268 121),(R Z7256 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2623,Z3778⟩,⟨⟨(R u68 Z361 68),Z5958,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1501 32),(R Z7566 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u53 Z2763 53),(R Z4380 u103 103)⟩,⟨⟨(R u78 Z695 78),Z6358,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u4 Z1822 4),(R u57 Z2951 57),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u53 Z1032 53),(R Z6730 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2224,Z3376,Z5408⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5746 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1328,(R Z7352 u64 64),Z1328,Z1328⟩,Z2680,Z3835⟩,⟨⟨Z440,Z6030,Z440,Z440⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z7679 u47 47),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,Z2859,(R Z4530 u103 103)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6484 u47 47),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,(R u68 Z1862 68),(R u121 Z3037 121),(R Z5129 u102 102)⟩,⟨⟨Z1093,(R Z6929 u47 47),Z1093,Z1093⟩,(R Z2267 u48 48),Z3531,(R Z5531 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5816 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1377 91),(R Z7433 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u53 Z2722 53),Z3878⟩,⟨⟨(R u4 Z564 4),Z6134,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1620 32),(R Z7758 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2906,(R (R Z4640 u109 109) u124 124)⟩,⟨⟨Z889,Z6550,Z889,Z889⟩,Z2030,(R u121 (R u117 Z3149 117) 121),Z5182⟩,⟨⟨(R u87 Z1158 87),(R Z7021 u64 64),(R u87 Z1158 87),(R u87 Z1158 87)⟩,(R u112 Z2488 112),Z3614,Z5580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5684 u102 102) u109 109) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1212 87),Z7178,(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2576,Z3726⟩,⟨⟨(R Z277 u102 102),(R Z5862 u126 126),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1459,(R Z7486 u47 47),Z1459,Z1459⟩,(R u117 Z2751 117),(R Z4184 u126 126)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z6310,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,Z1765,(R u121 Z2936 121),(R Z4698 u124 124)⟩,⟨⟨(R u4 Z986 4),Z6654,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u42 Z2151 42),Z3331,(R (R Z5371 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5707 u102 102) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1296,(R Z7277 u64 64),Z1296,Z1296⟩,Z2649,Z3789⟩,⟨⟨(R u68 Z373 68),Z5974,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1507,(R Z7604 u64 64),Z1507,Z1507⟩,(R u53 Z2807 53),Z4419⟩,⟨⟨(R u78 Z699 78),(R Z6398 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u4 Z1831 4),(R u57 Z2955 57),(R Z4731 u126 126)⟩,⟨⟨(R u117 Z1058 117),(R Z6792 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2234,Z3418,(R Z5413 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5751 u103 103) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1333,(R Z7367 u47 47),Z1333,Z1333⟩,Z2693,Z3858⟩,⟨⟨(R Z490 u106 106),Z6050,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 (R u87 Z1590 87) 91),Z7688,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,(R Z2883 u64 64),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨Z811,(R Z6491 u64 64),Z811,Z811⟩,(R u53 Z1874 53),(R u121 (R u91 Z3041 91) 121),(R Z5137 u102 102)⟩,⟨⟨Z1103,(R Z6945 u64 64),Z1103,Z1103⟩,(R (R Z2316 u46 46) u47 47),Z3559,(R (R Z5540 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5827 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1387 91),(R Z7443 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u53 Z2728 53),Z3882⟩,⟨⟨(R u68 Z580 68),Z6174,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7775 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2910,(R (R Z4644 u109 109) u126 126)⟩,⟨⟨Z908,(R Z6566 u64 64),Z908,Z908⟩,Z2053,(R (R Z3182 u46 46) u64 64),(R Z5192 u126 126)⟩,⟨⟨(R u87 Z1163 87),(R Z7034 u47 47),(R u87 Z1163 87),(R u87 Z1163 87)⟩,(R u112 (R u110 Z2493 110) 112),Z3632,(R (R Z5584 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5694 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1224,(R Z7199 u47 47),Z1224,Z1224⟩,Z2600,Z3737⟩,⟨⟨(R u4 Z335 4),(R (R Z5866 u124 124) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1472,(R Z7511 u64 64),Z1472,Z1472⟩,(R u53 Z2755 53),Z4258⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z6326,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,Z1788,(R u121 Z2942 121),Z4705⟩,⟨⟨(R u68 Z1006 68),(R Z6678 u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R u42 Z2161 42) u46 46),Z3351,(R (R Z5394 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5727 u103 103) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1305,(R (R Z7291 u47 47) u64 64),Z1305,Z1305⟩,Z2665,Z3806⟩,⟨⟨(R u1 Z392 1),Z5994,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1515 32),Z7634,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2818 53),(R Z4496 u102 102)⟩,⟨⟨(R u15 Z710 15),Z6430,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u4 Z1837 4),Z2999,(R Z5080 u109 109)⟩,⟨⟨(R u117 Z1067 117),(R Z6855 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2238,Z3488,(R (R Z5521 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5792 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1338,(R (R Z7396 u47 47) u64 64),Z1338,Z1338⟩,Z2705,Z3862⟩,⟨⟨(R Z541 u79 79),Z6078,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1607 32),(R Z7704 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2895,(R Z4552 u103 103)⟩,⟨⟨(R u65 Z843 65),Z6514,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1928,(R Z3074 u64 64),(R Z5163 u126 126)⟩,⟨⟨Z1119,(R Z6989 u47 47),Z1119,Z1119⟩,(R Z2321 u47 47),Z3585,(R Z5561 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5832 u109 109) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1391 91),Z7453,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u53 Z2736 53),Z3886⟩,⟨⟨(R u68 Z589 68),(R Z6224 u47 47),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1694 65),(R Z7796 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2918 57),(R Z4648 u109 109)⟩,⟨⟨Z915,Z6582,Z915,Z915⟩,(R u112 Z2076 112),(R (R Z3232 u47 47) u64 64),(R Z5332 u109 109)⟩,⟨⟨(R u87 Z1172 87),(R Z7050 u47 47),(R u87 Z1172 87),(R u87 Z1172 87)⟩,(R u112 Z2497 112),Z3671,(R (R (R Z5655 u102 102) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5698 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1253 57),(R Z7245 u47 47),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2608,Z3756⟩,⟨⟨(R u4 Z346 4),(R Z5870 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1496,(R Z7538 u64 64),Z1496,Z1496⟩,(R u53 Z2759 53),Z4298⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z6342,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,Z1815,(R u57 Z2947 57),(R Z4716 u126 126)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6706 u47 47) u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2212 u47 47),Z3357,Z5404⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5731 u103 103) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1317,(R Z7317 u47 47),Z1317,Z1317⟩,Z2671,Z3828⟩,⟨⟨(R u65 Z415 65),Z6010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u78 Z1534 78),(R Z7659 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 (R u87 Z2836 87) 117),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u15 Z717 15),Z6450,(R u15 Z717 15),(R u15 Z717 15)⟩,(R u68 Z1854 68),(R u57 Z3010 57),Z5109⟩,⟨⟨Z1084,Z6907,Z1084,Z1084⟩,Z2242,Z3495,(R Z5527 u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5809 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 Z1372 91),Z7423,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2716 u124 124),Z3874⟩,⟨⟨(R u4 Z557 4),Z6114,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1612 32),(R Z7738 u47 47),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2901,(R Z4612 u124 124)⟩,⟨⟨Z882,(R Z6530 u64 64),Z882,Z882⟩,Z1981,(R u57 (R u53 Z3116 53) 57),(R Z5171 u109 109)⟩,⟨⟨Z1126,(R Z7006 u47 47),Z1126,Z1126⟩,(R u112 (R u110 Z2482 110) 112),Z3594,(R Z5574 u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5836 u109 109) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1407 32),(R Z7458 u47 47),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u117 Z2740 117),(R Z4148 u103 103)⟩,⟨⟨(R u15 Z611 15),Z6254,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u42 Z1723 42),(R (R Z7831 u47 47) u64 64),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u57 Z2927 57),Z4680⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R Z6618 u47 47),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,(R u57 (R u42 Z2089 42) 57),Z3256,(R Z5338 u126 126)⟩,⟨⟨(R u87 Z1181 87),(R Z7081 u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u57 (R u53 Z2512 53) 57),Z3684,(R Z5674 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5679 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u23 23),(R Z7142 u47 47),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R u121 (R u117 Z2551 117) 121),Z3710⟩,⟨⟨(R Z254 u14 14),Z5859,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1423 91),(R Z7476 u47 47),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u117 Z2747 117),Z4174⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6298,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R Z1762 u106 106),(R u121 Z2932 121),Z4692⟩,⟨⟨(R u4 Z980 4),Z6646,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u42 Z2138 42),(R u112 Z3298 112),(R (R Z5361 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5704 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7262 u47 47),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2634,Z3780⟩,⟨⟨(R u68 Z366 68),Z5962,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1502 32),(R Z7577 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u117 Z2780 117),Z4408⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z6362,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,(R u4 Z1825 4),(R u57 (R u42 Z2952 42) 57),(R Z4726 u124 124)⟩,⟨⟨(R u53 Z1041 53),Z6734,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2228,Z3380,(R Z5409 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5747 u103 103) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1330,Z7354,Z1330,Z1330⟩,Z2681,Z3837⟩,⟨⟨(R Z461 u14 14),Z6034,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1557 32),(R Z7681 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2878,(R Z4534 u103 103)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6486,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,(R u68 Z1863 68),(R u121 (R u91 Z3038 91) 121),(R (R Z5130 u102 102) u109 109)⟩,⟨⟨Z1098,(R Z6931 u64 64),Z1098,Z1098⟩,(R u112 Z2273 112),Z3534,(R (R Z5534 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5823 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1379 91),Z7434,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u53 Z2724 53),Z3879⟩,⟨⟨(R u4 Z566 4),Z6150,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1623 32),(R Z7762 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2907,(R (R Z4641 u109 109) u126 126)⟩,⟨⟨Z890,(R Z6558 u47 47),Z890,Z890⟩,Z2033,(R (R Z3179 u46 46) u64 64),(R Z5185 u126 126)⟩,⟨⟨(R u87 Z1160 87),(R Z7026 u64 64),(R u87 Z1160 87),(R u87 Z1160 87)⟩,(R u112 Z2489 112),Z3615,(R Z5581 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1215 87),(R Z7185 u47 47),(R u87 Z1215 87),(R u87 Z1215 87)⟩,Z2581,Z3729⟩,⟨⟨Z281,(R Z5863 u124 124),Z281,Z281⟩,⟨Z1469,(R (R Z7487 u47 47) u64 64),Z1469,Z1469⟩,(R u117 Z2752 117),Z4185⟩,⟨⟨(R u78 Z683 78),Z6314,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1771,(R u121 Z2937 121),(R Z4700 u124 124)⟩,⟨⟨(R u4 Z987 4),(R Z6662 u47 47),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R u42 Z2157 42) u46 46),Z3337,(R Z5372 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5719 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1299,(R Z7280 u47 47),Z1299,Z1299⟩,Z2660,Z3797⟩,⟨⟨(R u68 Z377 68),Z5978,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1509,(R Z7622 u64 64),Z1509,Z1509⟩,(R u53 Z2808 53),(R Z4480 u102 102)⟩,⟨⟨(R u15 Z706 15),Z6406,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u4 Z1833 4),(R u57 (R u42 Z2956 42) 57),(R Z4732 u126 126)⟩,⟨⟨(R u117 Z1059 117),(R Z6805 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2235,Z3422,(R (R Z5415 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5752 u103 103) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1334,(R Z7369 u64 64),Z1334,Z1334⟩,Z2698,Z3859⟩,⟨⟨(R Z517 u27 27),Z6054,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1592 91),(R Z7694 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2890,(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z6492 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u53 Z1879 53),Z3060,(R (R Z5140 u103 103) u109 109)⟩,⟨⟨Z1113,(R Z6958 u64 64),Z1113,Z1113⟩,(R (R Z2318 u46 46) u47 47),Z3566,(R Z5541 u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5829 u109 109) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1388 91),Z7444,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u53 Z2729 53),Z3883⟩,⟨⟨(R u68 Z581 68),Z6182,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R Z7781 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2911,(R Z4645 u109 109)⟩,⟨⟨Z911,(R Z6568 u64 64),Z911,Z911⟩,(R Z2055 u48 48),(R Z3183 u46 46),(R Z5328 u102 102)⟩,⟨⟨(R u87 Z1164 87),(R (R Z7035 u47 47) u64 64),(R u87 Z1164 87),(R u87 Z1164 87)⟩,(R u112 (R u110 Z2494 110) 112),Z3637,(R Z5585 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5695 u102 102) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1234 u96 96),(R Z7201 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2602,Z3738⟩,⟨⟨(R u4 Z339 4),(R Z5867 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1473,(R Z7521 u64 64),Z1473,Z1473⟩,(R u53 Z2756 53),(R Z4284 u109 109)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z6330,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,Z1799,(R u121 Z2943 121),Z4706⟩,⟨⟨(R u68 Z1008 68),Z6682,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2189,Z3352,(R (R Z5395 u109 109) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5728 u103 103) u109 109),Z88,Z88⟩,⟨Z1310,Z7297,Z1310,Z1310⟩,Z2666,Z3823⟩,⟨⟨(R u1 Z395 1),Z5998,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1518,(R Z7642 u64 64),Z1518,Z1518⟩,(R u53 Z2820 53),(R Z4498 u102 102)⟩,⟨⟨(R u15 Z711 15),Z6442,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u68 Z1848 68),(R u57 Z3000 57),Z5082⟩,⟨⟨(R u117 Z1069 117),(R Z6873 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2239,Z3489,(R Z5523 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5793 u109 109) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1339,Z7403,Z1339,Z1339⟩,(R Z2713 u124 124),Z3866⟩,⟨⟨(R u4 Z548 4),(R Z6098 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1608 32),(R Z7711 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2896,(R Z4592 u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z6524 u47 47),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1937,(R Z3075 u64 64),(R Z5166 u109 109)⟩,⟨⟨Z1123,(R Z6991 u64 64),Z1123,Z1123⟩,(R u112 Z2433 112),Z3589,(R (R Z5563 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5833 u109 109) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1392 91),Z7454,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u117 Z2737 117),Z4126⟩,⟨⟨(R u68 Z592 68),Z6226,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),(R Z7807 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2920 57),Z4674⟩,⟨⟨Z916,(R Z6590 u47 47),Z916,Z916⟩,(R (R Z2079 u102 102) u103 103),(R Z3233 u64 64),Z5334⟩,⟨⟨(R u87 Z1177 87),(R Z7065 u47 47),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u112 Z2499 112),Z3674,(R (R (R Z5661 u102 102) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5699 u102 102) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1254 57),(R Z7247 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2609,Z3763⟩,⟨⟨(R u4 Z347 4),(R Z5871 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1498,(R Z7551 u64 64),Z1498,Z1498⟩,(R u53 Z2760 53),(R Z4303 u124 124)⟩,⟨⟨(R u78 Z692 78),(R Z6346 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1816 u103 103),(R u57 Z2948 57),Z4720⟩,⟨⟨(R u68 Z1015 68),(R (R Z6708 u47 47) u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2219,Z3359,(R Z5405 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5738 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1325,(R Z7340 u47 47),Z1325,Z1325⟩,Z2674,Z3829⟩,⟨⟨(R u65 Z424 65),(R Z6018 u47 47),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u78 Z1543 78),(R Z7666 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2843 117),(R (R Z4508 u102 102) u126 126)⟩,⟨⟨(R u15 Z719 15),Z6454,(R u15 Z719 15),(R u15 Z719 15)⟩,(R u68 Z1857 68),(R u57 Z3011 57),(R Z5112 u124 124)⟩,⟨⟨Z1087,(R Z6914 u47 47),Z1087,Z1087⟩,(R u42 Z2245 42),Z3498,(R Z5528 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5811 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z1373 91),Z7424,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2717 u124 124),Z3875⟩,⟨⟨(R u4 Z560 4),Z6122,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1614 32),(R Z7740 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2903,(R Z4616 u126 126)⟩,⟨⟨Z885,Z6534,Z885,Z885⟩,Z1984,(R u57 (R u53 Z3122 53) 57),Z5178⟩,⟨⟨Z1127,(R Z7008 u64 64),Z1127,Z1127⟩,(R u112 (R u110 Z2483 110) 112),Z3595,(R Z5575 u126 126)⟩⟩,⟨⟨⟨Z225,(R (R Z5837 u109 109) u126 126),Z225,Z225⟩,⟨(R u32 Z1412 32),(R Z7460 u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u117 Z2741 117),Z4166⟩,⟨⟨(R u15 Z613 15),Z6274,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u42 Z1726 42),(R Z7834 u47 47),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u57 Z2928 57),(R Z4683 u124 124)⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R Z6626 u64 64),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,(R u57 Z2095 57),Z3258,Z5339⟩,⟨⟨Z1182,(R Z7117 u64 64),Z1182,Z1182⟩,(R u57 (R u53 Z2518 53) 57),Z3690,(R Z5675 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5681 u102 102) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1209 87),(R Z7144 u64 64),(R u87 Z1209 87),(R u87 Z1209 87)⟩,Z2560,Z3713⟩,⟨⟨(R u78 Z262 78),(R (R Z5860 u124 124) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7478 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u117 Z2748 117),(R Z4178 u124 124)⟩,⟨⟨(R u78 Z679 78),Z6302,(R u78 Z679 78),(R u78 Z679 78)⟩,(R (R Z1763 u102 102) u106 106),(R u121 Z2933 121),Z4694⟩,⟨⟨(R u4 Z982 4),(R Z6650 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u42 Z2140 42),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z5362 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5705 u102 102) u124 124) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7264 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2635,Z3782⟩,⟨⟨(R u68 Z367 68),Z5966,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1504 32),(R Z7587 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2783 117),Z4417⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z6390 u47 47),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,(R u4 Z1827 4),(R u57 Z2953 57),(R Z4728 u124 124)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z6784,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,Z2230,Z3413,Z5411⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5749 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1331,(R Z7359 u47 47),Z1331,Z1331⟩,Z2689,Z3841⟩,⟨⟨(R u78 Z472 78),Z6038,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z7686 u47 47) u64 64),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R Z2880 u64 64),(R Z4536 u103 103)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z6489 u64 64),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,(R u68 Z1864 68),(R u121 Z3039 121),(R Z5132 u102 102)⟩,⟨⟨Z1100,Z6936,Z1100,Z1100⟩,(R u112 Z2275 112),Z3547,(R Z5537 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5825 u109 109) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1381 91),Z7435,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u53 Z2725 53),Z3880⟩,⟨⟨(R u68 Z574 68),(R Z6158 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z7767 u47 47) u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2908,(R (R Z4642 u109 109) u126 126)⟩,⟨⟨Z899,(R Z6560 u47 47),Z899,Z899⟩,Z2034,(R Z3180 u64 64),(R (R Z5190 u124 124) u126 126)⟩,⟨⟨(R u87 Z1161 87),(R Z7028 u47 47),(R u87 Z1161 87),(R u87 Z1161 87)⟩,(R u112 (R u110 Z2491 110) 112),Z3619,(R Z5582 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5686 u102 102) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1218 87),(R Z7187 u64 64),(R u87 Z1218 87),(R u87 Z1218 87)⟩,Z2582,Z3733⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5864 u126 126),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1470,(R Z7500 u64 64),Z1470,Z1470⟩,Z2753,Z4187⟩,⟨⟨(R u78 Z684 78),Z6316,(R u78 Z684 78),(R u78 Z684 78)⟩,Z1777,(R u121 Z2938 121),(R Z4702 u126 126)⟩,⟨⟨(R u4 Z990 4),Z6666,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R u42 Z2159 42) u46 46),Z3339,(R Z5388 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5723 u103 103) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1300,(R Z7282 u64 64),Z1300,Z1300⟩,Z2661,Z3799⟩,⟨⟨(R u68 Z379 68),Z5982,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1511 32),(R (R Z7631 u47 47) u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2809 53),(R (R Z4484 u102 102) u109 109)⟩,⟨⟨(R u15 Z707 15),Z6410,(R u15 Z707 15),(R u15 Z707 15)⟩,(R u4 Z1834 4),(R u121 Z2981 121),Z5074⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z6828 u64 64),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,Z2236,Z3424,(R Z5416 u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5790 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1336,(R Z7382 u64 64),Z1336,Z1336⟩,Z2699,Z3860⟩,⟨⟨(R u91 Z529 91),Z6062,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u87 Z1594 87),(R Z7696 u64 64),(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2892,(R (R Z4546 u103 103) u126 126)⟩,⟨⟨(R u1 Z819 1),Z6494,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u53 Z1885 53),Z3072,(R Z5147 u103 103)⟩,⟨⟨Z1114,(R Z6970 u64 64),Z1114,Z1114⟩,(R (R Z2319 u46 46) u47 47),Z3568,Z5554⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5830 u109 109) u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u91 Z1389 91),(R Z7450 u47 47),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u53 Z2732 53),Z3884⟩,⟨⟨(R u68 Z586 68),Z6194,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R Z7786 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2914 57),(R Z4646 u109 109)⟩,⟨⟨Z913,Z6570,Z913,Z913⟩,(R Z2056 u48 48),(R (R Z3184 u46 46) u64 64),(R Z5329 u103 103)⟩,⟨⟨(R u87 Z1165 87),(R Z7036 u64 64),(R u87 Z1165 87),(R u87 Z1165 87)⟩,(R u112 (R u110 Z2495 110) 112),Z3641,(R Z5586 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5696 u102 102) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z7235 u47 47),Z1235,Z1235⟩,Z2606,Z3739⟩,⟨⟨(R u4 Z341 4),(R Z5868 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1476,(R Z7528 u47 47),Z1476,Z1476⟩,(R u53 Z2757 53),Z4294⟩,⟨⟨(R u78 Z689 78),(R Z6338 u47 47),(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1813 u103 103),(R u121 Z2945 121),Z4707⟩,⟨⟨(R u68 Z1010 68),(R Z6686 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2198,Z3353,(R Z5396 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5729 u103 103) u109 109) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1311,(R Z7304 u47 47),Z1311,Z1311⟩,Z2667,Z3826⟩,⟨⟨(R u1 Z398 1),Z6002,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1531,Z7643,Z1531,Z1531⟩,(R u117 Z2833 117),(R (R Z4502 u102 102) u124 124)⟩,⟨⟨(R u15 Z713 15),(R Z6446 u64 64),(R u15 Z713 15),(R u15 Z713 15)⟩,(R u68 Z1851 68),(R u57 Z3001 57),(R Z5086 u126 126)⟩,⟨⟨Z1076,(R Z6898 u47 47),Z1076,Z1076⟩,Z2240,Z3491,(R (R Z5524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5794 u109 109) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u91 Z1368 91),(R Z7408 u47 47),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R Z2714 u124 124),Z3868⟩,⟨⟨(R u4 Z551 4),(R Z6100 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1609 32),(R Z7722 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2899,Z4600⟩,⟨⟨Z864,Z6526,Z864,Z864⟩,(R Z1945 u46 46),(R Z3078 u64 64),(R (R Z5169 u109 109) u124 124)⟩,⟨⟨Z1124,(R Z6998 u47 47),Z1124,Z1124⟩,(R (R (R Z2453 u79 79) u103 103) u109 109),Z3591,(R (R Z5564 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5834 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1393 91),Z7455,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u117 Z2738 117),Z4134⟩,⟨⟨Z595,(R Z6230 u64 64),Z595,Z595⟩,⟨Z1712,(R Z7822 u64 64),Z1712,Z1712⟩,(R u57 Z2921 57),Z4676⟩,⟨⟨Z917,(R Z6592 u47 47),Z917,Z917⟩,Z2083,(R (R Z3234 u47 47) u64 64),Z5336⟩,⟨⟨(R u87 Z1178 87),Z7073,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u112 Z2500 112),Z3675,(R (R Z5662 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5701 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1256 u27 27),Z7249,(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2611,Z3775⟩,⟨⟨(R u4 Z351 4),(R (R Z5872 u124 124) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1499,(R Z7556 u64 64),Z1499,Z1499⟩,(R u53 Z2761 53),(R Z4308 u126 126)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z6350,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,(R Z1817 u103 103),(R u57 (R u42 Z2949 42) 57),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u68 Z1016 68),(R Z6710 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2220,Z3373,(R Z5406 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5740 u103 103) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1326,(R Z7342 u64 64),Z1326,Z1326⟩,Z2675,Z3830⟩,⟨⟨(R u65 Z428 65),Z6022,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z7672 u64 64),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u117 (R u87 Z2845 87) 117),(R Z4512 u102 102)⟩,⟨⟨(R u15 Z722 15),Z6462,(R u15 Z722 15),(R u15 Z722 15)⟩,(R u68 Z1859 68),(R u57 Z3013 57),(R Z5113 u126 126)⟩,⟨⟨Z1088,(R Z6916 u64 64),Z1088,Z1088⟩,(R u42 Z2256 42),Z3505,(R (R Z5529 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5814 u124 124) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1374 91),Z7425,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R Z2718 u124 124),Z3876⟩,⟨⟨(R u4 Z561 4),Z6126,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1617 32),(R Z7747 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2904,Z4620⟩,⟨⟨Z887,Z6538,Z887,Z887⟩,(R Z1998 u47 47),(R u57 (R u53 Z3123 53) 57),(R Z5180 u124 124)⟩,⟨⟨Z1128,(R Z7015 u64 64),Z1128,Z1128⟩,(R u112 (R u110 Z2484 110) 112),Z3596,Z5576⟩⟩,⟨⟨⟨Z228,(R Z5855 u126 126),Z228,Z228⟩,⟨(R u32 Z1413 32),(R Z7467 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u117 Z2742 117),Z4168⟩,⟨⟨(R u15 Z615 15),(R Z6282 u47 47),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u42 Z1729 42),(R Z7836 u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u57 Z2929 57),(R Z4684 u124 124)⟩,⟨⟨(R u4 Z973 4),Z6630,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 Z2123 121),Z3259,(R Z5354 u102 102)⟩,⟨⟨(R u32 Z1193 32),(R Z7127 u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3691,(R Z5676 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5683 u102 102) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1211 87),(R (R Z7171 u47 47) u64 64),(R u87 Z1211 87),(R u87 Z1211 87)⟩,Z2573,Z3719⟩,⟨⟨(R u78 Z268 78),(R Z5861 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1447,(R Z7482 u64 64),Z1447,Z1447⟩,(R u117 Z2750 117),(R Z4180 u124 124)⟩,⟨⟨(R u78 Z681 78),Z6306,(R u78 Z681 78),(R u78 Z681 78)⟩,(R (R Z1764 u102 102) u106 106),(R u121 Z2934 121),Z4696⟩,⟨⟨(R u4 Z984 4),(R Z6652 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u42 Z2145 42),Z3319,(R Z5368 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5706 u102 102) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1288,(R Z7275 u47 47),Z1288,Z1288⟩,Z2639,Z3787⟩,⟨⟨(R u68 Z372 68),Z5970,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1505,(R Z7596 u64 64),Z1505,Z1505⟩,(R u117 Z2786 117),Z4418⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z6394,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,(R u4 Z1828 4),(R u57 (R u42 Z2954 42) 57),(R Z4730 u126 126)⟩,⟨⟨(R u117 Z1056 117),Z6785,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2233,Z3417,(R Z5412 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1332,(R Z7361 u64 64),Z1332,Z1332⟩,Z2692,Z3854⟩,⟨⟨(R u78 Z478 78),Z6042,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u15 Z1569 15),(R Z7687 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2881 u64 64),(R Z4540 u103 103)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6490 u64 64),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,Z1865,(R u121 (R u91 Z3040 91) 121),(R (R Z5136 u102 102) u126 126)⟩,⟨⟨Z1101,(R Z6943 u47 47),Z1101,Z1101⟩,(R (R Z2292 u106 106) u124 124),Z3550,(R (R Z5539 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5826 u109 109) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1384 91),(R Z7441 u47 47),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u53 Z2726 53),Z3881⟩,⟨⟨(R u68 Z577 68),(R Z6166 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z7768 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2909,(R (R Z4643 u109 109) u126 126)⟩,⟨⟨Z901,Z6562,Z901,Z901⟩,(R Z2052 u48 48),(R (R Z3181 u46 46) u64 64),(R Z5191 u124 124)⟩,⟨⟨(R u87 Z1162 87),(R Z7030 u64 64),(R u87 Z1162 87),(R u87 Z1162 87)⟩,(R u112 (R u110 Z2492 110) 112),Z3620,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5693 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1221,Z7192,Z1221,Z1221⟩,Z2585,Z3735⟩,⟨⟨Z334,Z5865,Z334,Z334⟩,⟨Z1471,Z7502,Z1471,Z1471⟩,(R u53 Z2754 53),Z4188⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z6318,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,Z1782,(R u121 Z2939 121),(R Z4704 u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z6670 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u42 Z2160 42),Z3341,Z5389⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5726 u103 103) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1302,(R Z7290 u47 47),Z1302,Z1302⟩,Z2662,Z3801⟩,⟨⟨(R u1 Z389 1),Z5990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1513 32),Z7633,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2817 53),(R Z4491 u102 102)⟩,⟨⟨(R u15 Z708 15),Z6426,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u4 Z1836 4),(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z5076 u102 102)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z6847 u64 64),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,Z2237,Z3427,(R Z5417 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5791 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1337,(R Z7387 u64 64),Z1337,Z1337⟩,Z2704,Z3861⟩,⟨⟨(R u91 Z535 91),Z6066,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R u87 Z1597 87) 91),(R Z7702 u47 47),(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,Z2894,(R (R Z4548 u103 103) u126 126)⟩,⟨⟨(R u65 Z840 65),Z6498,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z3073 u64 64),Z5159⟩,⟨⟨Z1115,(R Z6981 u64 64),Z1115,Z1115⟩,(R Z2320 u46 46),Z3570,(R Z5556 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5831 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1390 91),(R Z7452 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u53 Z2735 53),Z3885⟩,⟨⟨(R u68 Z587 68),(R Z6222 u47 47),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),(R (R Z7795 u47 47) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2917 57),(R Z4647 u109 109)⟩,⟨⟨Z914,Z6578,Z914,Z914⟩,(R u112 Z2073 112),Z3211,Z5331⟩,⟨⟨(R u87 Z1169 87),Z7047,(R u87 Z1169 87),(R u87 Z1169 87)⟩,(R u112 (R u110 Z2496 110) 112),Z3651,(R (R Z5654 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5697 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),(R Z7237 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2607,Z3741⟩,⟨⟨(R u4 Z345 4),(R (R Z5869 u124 124) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1495,(R Z7530 u64 64),Z1495,Z1495⟩,(R u53 Z2758 53),Z4296⟩,⟨⟨(R u78 Z690 78),(R Z6340 u47 47),(R u78 Z690 78),(R u78 Z690 78)⟩,(R Z1814 u103 103),Z2946,Z4708⟩,⟨⟨(R u68 Z1012 68),(R Z6702 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2210 u47 47),Z3355,Z5403⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1316,(R Z7306 u64 64),Z1316,Z1316⟩,Z2668,Z3827⟩,⟨⟨(R u1 Z404 1),Z6006,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u78 Z1532 78),(R Z7651 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2834 117),(R (R Z4504 u102 102) u124 124)⟩,⟨⟨(R u15 Z716 15),(R Z6448 u64 64),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u68 Z1853 68),(R u57 Z3002 57),(R Z5107 u109 109)⟩,⟨⟨Z1081,(R Z6900 u64 64),Z1081,Z1081⟩,Z2241,Z3493,(R Z5526 u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5795 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z1370 91),(R Z7410 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2715,Z3873⟩,⟨⟨(R u4 Z554 4),Z6110,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),(R (R Z7731 u47 47) u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2900,Z4608⟩,⟨⟨Z879,(R Z6529 u64 64),Z879,Z879⟩,(R Z1949 u46 46),(R u57 (R u53 Z3110 53) 57),(R (R Z5170 u109 109) u126 126)⟩,⟨⟨Z1125,(R Z7000 u64 64),Z1125,Z1125⟩,(R u112 (R u110 Z2481 110) 112),Z3593,(R Z5565 u109 109)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1394,Z7456,Z1394,Z1394⟩,(R u117 Z2739 117),(R Z4142 u102 102)⟩,⟨⟨Z599,Z6234,Z599,Z599⟩,⟨(R u42 Z1717 42),(R Z7824 u47 47),(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u57 Z2922 57),Z4678⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z6598 u64 64),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,(R u57 (R u42 Z2086 42) 57),(R (R Z3235 u47 47) u64 64),(R Z5337 u124 124)⟩,⟨⟨(R u87 Z1179 87),(R Z7079 u47 47),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u112 Z2505 112),Z3677,(R (R Z5672 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5702 u102 102) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7254 u47 47),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2613,Z3776⟩,⟨⟨(R u4 Z352 4),Z5954,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,(R (R Z7565 u47 47) u64 64),Z1500,Z1500⟩,(R u53 Z2762 53),Z4310⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6354,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,Z1818,(R u57 Z2950 57),(R (R Z4723 u124 124) u126 126)⟩,⟨⟨Z1023,(R Z6712 u64 64),Z1023,Z1023⟩,Z2222,Z3375,Z5407⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5744 u103 103) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1327,(R Z7350 u47 47),Z1327,Z1327⟩,Z2677,Z3833⟩,⟨⟨Z436,(R Z6026 u64 64),Z436,Z436⟩,⟨Z1553,(R Z7677 u64 64),Z1553,Z1553⟩,(R u117 (R u87 Z2847 87) 117),(R (R Z4524 u103 103) u109 109)⟩,⟨⟨Z758,Z6474,Z758,Z758⟩,(R u68 Z1860 68),(R u121 Z3036 121),Z5114⟩,⟨⟨Z1090,Z6922,Z1090,Z1090⟩,(R u42 Z2258 42),Z3527,(R (R Z5530 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5815 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1375 91),(R Z7431 u47 47),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u53 Z2721 53),Z3877⟩,⟨⟨(R u4 Z563 4),Z6130,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1618 32),(R Z7753 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2905,(R Z4632 u109 109)⟩,⟨⟨Z888,Z6546,Z888,Z888⟩,(R Z2001 u47 47),(R u121 (R u117 Z3142 117) 121),(R Z5181 u126 126)⟩,⟨⟨(R u87 Z1157 87),(R Z7019 u47 47),(R u87 Z1157 87),(R u87 Z1157 87)⟩,(R u112 Z2487 112),Z3613,(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5856,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1418 u27 27),(R Z7471 u47 47),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u117 Z2744 117),Z4170⟩,⟨⟨(R u78 Z631 78),(R Z6284 u47 47),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1735,(R (R Z7841 u47 47) u64 64),Z1735,Z1735⟩,(R u121 Z2930 121),(R Z4688 u126 126)⟩,⟨⟨(R u4 Z976 4),Z6634,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 Z2125 121),Z3260,(R (R Z5355 u102 102) u109 109)⟩,⟨⟨(R u32 Z1196 32),(R Z7134 u47 47),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3692,(R (R Z5677 u102 102) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18043 ok18043)
