import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19653 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 119852807847964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 124804099604494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332690034775) (lf 6936696432321592819738) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 24740957888523) (lf 9150593961442522431532) (lf 24740957888523) (lf 24740957888523)) (node (lf 94905178124558541550665770) (lf 124807723647024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1044961022799544484) (lf 828753595062485030) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163)) (node (node (lf 5972959257) (lf 8043744288718243676218) (lf 5972959257) (lf 5972959257)) (node (lf 14564335817) (lf 720652909414711308) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 999917870841004094) (lf 16980484269) (lf 16980484269)) (lf 138547525812252)) (node (node (lf 1843361) (lf 1135033558256894030) (lf 1843361) (lf 1843361)) (node (lf 122610110881991) (lf 7969885230639977381902) (lf 122610110881991) (lf 122610110881991)) (lf 66528306077785) (lf 1135024762768031830))) (node (node (node (lf 172037) (lf 1144031961552699420) (lf 172037) (lf 172037)) (node (lf 96218677297294) (lf 1022418280549646358) (lf 96218677297294) (lf 96218677297294)) (node (lf 17114587355) (lf 8117414153830718210074) (lf 17114587355) (lf 17114587355)) (lf 3457325)) (node (node (lf 1187857) (lf 8264979110216524578862) (lf 1187857) (lf 1187857)) (node (lf 1548461) (lf 124808529051710) (lf 1548461) (lf 1548461)) (node (lf 57731273498697) (lf 990893079265738800) (lf 57731273498697) (lf 57731273498697)) (lf 3506539)) (node (node (lf 12550627475) (lf 9371954898024021098554) (lf 12550627475) (lf 12550627475)) (node (lf 100344827939109294114947084) (lf 999876089398820876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130857723298000) (lf 95666437718062)) (node (node (lf 8412490009117514285188) (lf 9372081014206750490710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 53332287348761) (lf 81368021598228) (lf 53332287348761) (lf 53332287348761)) (lf 1007707) (lf 1144037459110920197))) (node (node (node (lf 204817) (lf 1135043453861691420) (lf 204817) (lf 204817)) (node (lf 12685090995) (lf 1022418281220735008) (lf 12685090995) (lf 12685090995)) (node (lf 53332287299617) (lf 8117414157129253093408) (lf 53332287299617) (lf 53332287299617)) (lf 3277113)) (node (node (lf 14027071633) (lf 9298122879135705120814) (lf 14027071633) (lf 14027071633)) (node (lf 1613893) (lf 1022439175163199568) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 8117414170323392626744) (lf 909387) (lf 909387)) (lf 3441021)) (node (node (lf 18143888187405) (lf 981902372551442508) (lf 18143888187405) (lf 18143888187405)) (node (lf 15101206673) (lf 6124985643284297842702) (lf 15101206673) (lf 15101206673)) (lf 2023651) (lf 981886982408585274)) (node (node (lf 3825541159) (lf 9150621011627589025888) (lf 3825541159) (lf 3825541159)) (node (lf 9150593986187843141784) (lf 8117306065240637866006) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8523800687) (lf 1135043454465704056))) (node (node (node (lf 1646745) (lf 1026915279751970860) (lf 1646745) (lf 1646745)) (node (lf 4228325399) (lf 1022418281623388198) (lf 4228325399) (lf 4228325399)) (node (lf 1013431976446263456) (lf 8117396144929766834212) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457359)) (node (node (lf 1243006692703223812) (lf 9298276001523035996206) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1035945575395639430) (lf 6789068428839538032652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859755) (lf 7969885255928744820796) (lf 1859755) (lf 1859755)) (lf 102263641554972)) (node (node (lf 14966595727) (lf 981902372551442510) (lf 14966595727) (lf 14966595727)) (node (lf 14832672917) (lf 8117315068041846112270) (lf 14832672917) (lf 14832672917)) (lf 8121147479) (lf 125353251864652)) (node (node (lf 3154485291) (lf 1130491476795719692) (lf 3154485291) (lf 3154485291)) (node (lf 1810525) (lf 846759197478977558) (lf 1810525) (lf 1810525)) (lf 3547567) (lf 963865983540641820)))) (node (node (node (node (lf 1597573) (lf 138546787221532) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 1130522263255973902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 69825498701911) (lf 8117306067439661121562) (lf 69825498701911) (lf 69825498701911)) (lf 3227927)) (node (node (lf 81000833945388945089052676) (lf 9150611975841031946284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94905178124557991190806554) (lf 124809468690480) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798918) (lf 846767993571999782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845)) (node (node (lf 14563877015) (lf 9150548933142830039098) (lf 14563877015) (lf 14563877015)) (node (lf 1663051) (lf 7969714092754625363980) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1044957166320730174) (lf 8523735119) (lf 8523735119)) (lf 837764097616855084)) (node (node (lf 11208532131) (lf 8265123247394833252438) (lf 11208532131) (lf 11208532131)) (node (lf 135804250415255) (lf 5903651739295679725588) (lf 135804250415255) (lf 135804250415255)) (lf 66527500640313) (lf 1026940570734198874))) (node (node (node (lf 1220741) (lf 1144034160575987740) (lf 1220741) (lf 1220741)) (node (lf 130853629116558) (lf 1022425977131155478) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332690051153) (lf 990876586591371290) (lf 53332690051153) (lf 53332690051153)) (lf 3522863)) (node (node (lf 5435957263) (lf 9371783754641110941742) (lf 5435957263) (lf 5435957263)) (node (lf 8523341883) (lf 138003608223806) (lf 8523341883) (lf 8523341883)) (node (lf 15638257865) (lf 990895278289027120) (lf 15638257865) (lf 15638257865)) (lf 3359091)) (node (node (lf 14698373275) (lf 9371972912422530613306) (lf 14698373275) (lf 14698373275)) (node (lf 52232238784527) (lf 846753699920838668) (lf 52232238784527) (lf 52232238784527)) (lf 974965) (lf 1008901982968873006)) (node (node (lf 96218610196643) (lf 9371954915616207143002) (lf 96218610196643) (lf 96218610196643)) (node (lf 12691900407449987383320) (lf 8117396136133673811988) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2056411) (lf 1035953267547095140))) (node (node (node (lf 1187975) (lf 8264925065921484406828) (lf 1187975) (lf 1187975)) (node (lf 12013838485) (lf 1022431475360464928) (lf 12013838485) (lf 12013838485)) (node (lf 123710025212121) (lf 7969930276531855818784) (lf 123710025212121) (lf 123710025212121)) (lf 3440955)) (node (node (lf 1812111379) (lf 9150566940944269787182) (lf 1812111379) (lf 1812111379)) (node (lf 13490495683) (lf 5460875833932270125068) (lf 13490495683) (lf 13490495683)) (node (lf 614443) (lf 999900278654746680) (lf 614443) (lf 614443)) (lf 3359103)) (node (node (lf 51129505521677) (lf 1008926169741606988) (lf 51129505521677) (lf 51129505521677)) (node (lf 5839151123) (lf 6051207674188580175886) (lf 5839151123) (lf 5839151123)) (lf 2056403) (lf 1026922978682372154)) (node (node (lf 7046766629) (lf 9372063005305799114848) (lf 7046766629) (lf 7046766629)) (node (lf 104576584825608357357961290) (lf 7674593214670058078230) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140204511772910) (lf 1144050653854679160))) (node (node (node (lf 1006739467) (lf 1144008871808450604) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544570687510) (lf 137999849865254) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1876195) (lf 8191201135623248773156) (lf 1876195) (lf 1876195)) (lf 3424599)) (node (node (lf 10256777027746147745798) (lf 1008908577555447866) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286983) (lf 5682272791614206427148) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 8191345264005464424508) (lf 1941613) (lf 1941613)) (lf 117656670355484)) (node (node (lf 87971266216078) (lf 1135024762163740750) (lf 87971266216078) (lf 87971266216078)) (node (lf 120960373522580) (lf 999877188910448654) (lf 120960373522580) (lf 120960373522580)) (lf 1040503) (lf 139646903238732)) (node (node (lf 11611234467) (lf 124803965501452) (lf 11611234467) (lf 11611234467)) (node (lf 68725718605901) (lf 8191201127926667378710) (lf 68725718605901) (lf 68725718605901)) (lf 3260681) (lf 1035923578652311580)))) (node (node (node (node (lf 1597575) (lf 123151745400860) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 1022424877485293588) (lf 1433647) (lf 1433647)) (node (lf 69825364451407) (lf 8191102050933888303130) (lf 69825364451407) (lf 69825364451407)) (lf 3244315)) (node (node (lf 94567463469188) (lf 9371981911925203976236) (lf 94567463469188) (lf 94567463469188)) (node (lf 1126002723126591642) (lf 138001057824824) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805189808295) (lf 936839987327385638) (lf 135805189808295) (lf 135805189808295)) (lf 3424615)) (node (node (lf 12416458905) (lf 8486484160886587736122) (lf 12416458905) (lf 12416458905)) (node (lf 6107553867) (lf 8191093036038052151308) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 8560262136579375169606) (lf 2089199) (lf 2089199)) (lf 1026915282100977708)) (node (node (lf 55528357404707) (lf 9371927891819419615318) (lf 55528357404707) (lf 55528357404707)) (node (lf 8191327264458147414166) (lf 8191048004439824875540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708339416) (lf 1135026961925505114))) (node (node (node (lf 122887) (lf 1135030259721961500) (lf 122887) (lf 122887)) (node (lf 1369121227842846736) (lf 1022405086678351898) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6510338137) (lf 8191345245313766752282) (lf 6510338137) (lf 6510338137)) (lf 3309873)) (node (node (lf 3288604689) (lf 963865983540903982) (lf 3288604689) (lf 3288604689)) (node (lf 1540280) (lf 1022435875822960708) (lf 1540280) (lf 1540280)) (node (lf 15638241449) (lf 114354578505776) (lf 15638241449) (lf 15638241449)) (lf 3506547)) (node (node (lf 33537319477275) (lf 9298276008120105762874) (lf 33537319477275) (lf 33537319477275)) (node (lf 100949364644900102929465414) (lf 972854491232059404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974947) (lf 1116988374025961518)) (node (node (lf 783718705347707014) (lf 9371981937213971415130) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564384921) (lf 936830091722735636) (lf 14564384921) (lf 14564384921)) (lf 8389566557) (lf 1135032459349426276))) (node (node (node (lf 1187973) (lf 7896044227642150830124) (lf 1187973) (lf 1187973)) (node (lf 12684927125) (lf 1022408385884373028) (lf 12684927125) (lf 12684927125)) (node (lf 123709890961617) (lf 8191327234213792120864) (lf 123709890961617) (lf 123709890961617)) (lf 3350935)) (node (node (lf 10403111059) (lf 8486511175887282241582) (lf 10403111059) (lf 10403111059)) (node (lf 56630687948871) (lf 6124958620587021942796) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 8117540271112959230008) (lf 2056429) (lf 2056429)) (lf 3473791)) (node (node (lf 51131384569869) (lf 1117015860944044108) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728659) (lf 6125012664882062114830) (lf 1728659) (lf 1728659)) (lf 1728691) (lf 1135009369605242938)) (node (node (lf 11342766245) (lf 9372081021903331885156) (lf 11342766245) (lf 11342766245)) (node (lf 104576584825607806998102042) (lf 972859988790083606) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8523849849) (lf 1008900880973791260))) (node (node (node (lf 10403029131) (lf 9298122878036193493036) (lf 10403029131) (lf 10403029131)) (node (lf 1405189058262794264) (lf 1022431475763118118) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1876069) (lf 999889283538468900) (lf 1876069) (lf 1876069)) (lf 3277145)) (node (node (lf 1677910037) (lf 1144016568389828666) (lf 1677910037) (lf 1677910037)) (node (lf 5973352521) (lf 5903651734897633214476) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 999906875724562494) (lf 8389501005) (lf 8389501005)) (lf 123154228576284)) (node (node (lf 122056126677134) (lf 1117012562409111630) (lf 122056126677134) (lf 122056126677134)) (node (lf 52232775720983) (lf 8117396132835138928654) (lf 52232775720983) (lf 52232775720983)) (lf 17114800375) (lf 138547391594574)) (node (node (lf 11745452171) (lf 1130524462145044492) (lf 11745452171) (lf 11745452171)) (node (lf 53332555702301) (lf 990874387568115734) (lf 53332555702301) (lf 53332555702301)) (lf 3244301) (lf 102259816349724)))) (node (node (node (node (lf 1335443) (lf 981902372551442460) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 1022408384944848918) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101321431) (lf 828746997992718362) (lf 15101321431) (lf 15101321431)) (lf 3211553)) (node (node (lf 9961593089371192508422) (lf 837765193303277614) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 68723570860061) (lf 1130525564609478712) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076843046387410583718) (lf 1044926379994890278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359083)) (node (node (lf 1269787) (lf 8412724206189379584058) (lf 1269787) (lf 1269787)) (node (lf 51132727140421) (lf 8560036924712169029644) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718383) (lf 8191345275000580702288) (lf 17114718383) (lf 17114718383)) (lf 1135001673158066220)) (node (node (lf 11611218085) (lf 9371954913417183887446) (lf 11611218085) (lf 11611218085)) (node (lf 9076798001593970114710) (lf 8117288049742616723476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136904768684216) (lf 1026943869403299936))) (node (node (node (lf 1171591) (lf 1144039658134208540) (lf 1171591) (lf 1171591)) (node (lf 1532083) (lf 1022424877887946778) (lf 1532083) (lf 1532083)) (node (lf 6510321753) (lf 8117315077937450762272) (lf 6510321753) (lf 6510321753)) (lf 3506487)) (node (node (lf 10805715087) (lf 1135002771931119662) (lf 10805715087) (lf 10805715087)) (node (lf 12617973920) (lf 1022438074980466758) (lf 12617973920) (lf 12617973920)) (node (lf 893027) (lf 972885277557686320) (lf 893027) (lf 893027)) (lf 3219847)) (node (node (lf 51129237069845) (lf 119852807864396) (lf 51129237069845) (lf 51129237069845)) (node (lf 53331750412365) (lf 8117540246923703418892) (lf 53331750412365) (lf 53331750412365)) (lf 811059) (lf 1144009971924451374)) (node (node (lf 1035923583015338118) (lf 8486529217773582450784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16711950553) (lf 8191345242015231868948) (lf 16711950553) (lf 16711950553)) (lf 139105000063164) (lf 1117019160351539302))) (node (node (node (lf 1253521) (lf 9150422824656682041388) (lf 1253521) (lf 1253521)) (node (lf 103366039732372) (lf 1022438072698765348) (lf 103366039732372) (lf 103366039732372)) (node (lf 1013431976714764496) (lf 990882084149395492) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260743)) (node (node (lf 14161240211) (lf 9150611976940543574062) (lf 14161240211) (lf 14161240211)) (node (lf 127008023060679) (lf 5534689831825006821388) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 936852081955291196) (lf 2056431) (lf 2056431)) (lf 94566925828124)) (node (node (lf 10805797007) (lf 1144040757645852748) (lf 10805797007) (lf 10805797007)) (node (lf 14564352149) (lf 8117288046444081840142) (lf 14564352149) (lf 14564352149)) (lf 8389566565) (lf 1144016568994218042)) (node (node (lf 15637749925) (lf 1022398488668962828) (lf 15637749925) (lf 15637749925)) (node (lf 9224371956933029675210) (lf 828744798969462806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195139) (lf 1144008871808172060))) (node (node (node (lf 11476885643) (lf 9298140892434703007788) (lf 11476885643) (lf 11476885643)) (node (lf 16711622825) (lf 1022439172344627238) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132933) (lf 990883183661023270) (lf 130307766132933) (lf 130307766132933)) (lf 3473755)) (node (node (lf 2214797333) (lf 1035930175722340410) (lf 2214797333) (lf 2214797333)) (node (lf 15638012103) (lf 693631312589963276) (lf 15638012103) (lf 15638012103)) (node (lf 2072813) (lf 1044943972181000254) (lf 2072813) (lf 2072813)) (lf 126452897726492)) (node (node (lf 1297089471455658000) (lf 1135030259721961550) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 52232641372183) (lf 972855590743687182) (lf 52232641372183) (lf 52232641372183)) (lf 17114783959) (lf 981902375571374166)) (node (node (lf 33538393350181) (lf 1130485979371716622) (lf 33538393350181) (lf 33538393350181)) (node (lf 16980353243) (lf 8117504223624242528278) (lf 16980353243) (lf 16980353243)) (lf 3260687) (lf 1116994970222805020))))) (node (node (node (node (node (lf 1138821) (lf 123151745384476) (lf 1138821) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 1022418280012775438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332690034767) (lf 720660606935629850) (lf 53332690034767) (lf 53332690034767)) (lf 3277077)) (node (node (lf 24740957921293) (lf 9298167914032467279916) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550665754) (lf 124807857881136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1062975421309026468) (lf 7674674288259443916838) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408225)) (node (node (lf 5973155865) (lf 8265105217603160948794) (lf 5973155865) (lf 5973155865)) (node (lf 15638077641) (lf 6789122472035066576908) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 1044953867785797694) (lf 8523735143) (lf 8523735143)) (lf 139646903238684)) (node (node (lf 15100813465) (lf 1135043453861691470) (lf 15100813465) (lf 15100813465)) (node (lf 135804653084887) (lf 8560181040999756775438) (lf 135804653084887) (lf 135804653084887)) (lf 8121032793) (lf 1135024762902249558))) (node (node (node (lf 303109) (lf 1008926169741606940) (lf 303109) (lf 303109)) (node (lf 130853629149350) (lf 124804636590102) (lf 130853629149350) (lf 130853629149350)) (node (lf 17114587351) (lf 8191201130125690634266) (lf 17114587351) (lf 17114587351)) (lf 3408175)) (node (node (lf 1140973581) (lf 8412553062806469427246) (lf 1140973581) (lf 1140973581)) (node (lf 2072765) (lf 138003205521470) (lf 2072765) (lf 2072765)) (node (lf 15638257893) (lf 999900278654697520) (lf 15638257893) (lf 15638257893)) (lf 3539307)) (node (node (lf 14698111123) (lf 8486529196882861523002) (lf 14698111123) (lf 14698111123)) (node (lf 100344827939107644646129676) (lf 828739301411323916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15973843152) (lf 95666571952174)) (node (node (lf 1368103) (lf 8486511200076538052698) (lf 1368103) (lf 1368103)) (node (lf 66526963769369) (lf 990873288056373268) (lf 66526963769369) (lf 66526963769369)) (lf 1007675) (lf 1144037459580928096))) (node (node (node (lf 598033) (lf 1144050653250650140) (lf 598033) (lf 598033)) (node (lf 12416606373) (lf 137999447212064) (lf 12416606373) (lf 12416606373)) (node (lf 6510288929) (lf 8191201133424225517600) (lf 6510288929) (lf 6510288929)) (lf 3309881)) (node (node (lf 936836693155233932) (lf 9371909855430677545006) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 55530505150531) (lf 1022439175968505948) (lf 55530505150531) (lf 55530505150531)) (node (lf 909355) (lf 936849882932035640) (lf 909355) (lf 909355)) (lf 3473789)) (node (node (lf 33537319477269) (lf 1008923970718318668) (lf 33537319477269) (lf 33537319477269)) (node (lf 123159329702032) (lf 666610814337318926) (lf 123159329702032) (lf 123159329702032)) (lf 2023635) (lf 1008908580038639674)) (node (node (lf 7046766631) (lf 9298194964217533874272) (lf 7046766631) (lf 7046766631)) (node (lf 1794139) (lf 8191093041535610290198) (lf 1794139) (lf 1794139)) (lf 8523735135) (lf 1135043454599921784))) (node (node (node (lf 1646761) (lf 1008900880974069804) (lf 1646761) (lf 1646761)) (node (lf 3825524759) (lf 1130504672680280102) (lf 3825524759) (lf 3825524759)) (node (lf 1013430876934635680) (lf 8191183121224739258404) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490127)) (node (node (lf 1220755) (lf 9372062977818008420398) (lf 1220755) (lf 1220755)) (node (lf 1646665) (lf 666609714825691148) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 8191246184813662093372) (lf 2056363) (lf 2056363)) (lf 8926101532)) (node (node (lf 14966546583) (lf 1008923970718318670) (lf 14966546583) (lf 14966546583)) (node (lf 120960776290500) (lf 8191102044336818536462) (lf 120960776290500) (lf 120960776290500)) (lf 991351) (lf 136348368306252)) (node (node (lf 3959791659) (lf 124803965386764) (lf 3959791659) (lf 3959791659)) (node (lf 53332555817037) (lf 7305757412386998288406) (lf 53332555817037) (lf 53332555817037)) (lf 3383707) (lf 981880382318559260)))) (node (node (node (node (lf 1138823) (lf 139646433067036) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 1130525561790906382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 69825498701903) (lf 6936723453919357091866) (lf 69825498701903) (lf 69825498701903)) (lf 3277079)) (node (node (lf 81000834017446539126980612) (lf 9298185928430976794668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126003273486450858) (lf 138003608223792) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 108203214782563847118798886) (lf 8117414160427787976742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457381)) (node (node (lf 10805780629) (lf 9298122885732774887482) (lf 10805780629) (lf 10805780629)) (node (lf 5302231115) (lf 8117288045344570212364) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 7969885260326791331908) (lf 8523735087) (lf 8523735087)) (lf 963864887183458348)) (node (node (lf 12013854883) (lf 8412697199984778100822) (lf 12013854883) (lf 12013854883)) (node (lf 118211661586583) (lf 6789095454835348815892) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456473) (lf 1026940570868416602))) (node (node (node (lf 1351813) (lf 1026943867054456860) (lf 1351813) (lf 1351813)) (node (lf 1071952929991475342) (lf 1130512368188047382) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510338141) (lf 999883785980330010) (lf 6510338141) (lf 6510338141)) (lf 3178801)) (node (node (lf 2214731789) (lf 95662746730542) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 127558583386174) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257833) (lf 999902477677985840) (lf 15638257833) (lf 15638257833)) (lf 3391859)) (node (node (lf 981886983751221386) (lf 9150620990736868098106) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 52232104534087) (lf 8117414146134136815628) (lf 52232104534087) (lf 52232104534087)) (lf 958563) (lf 1008901983103090734)) (node (node (lf 127004935774371) (lf 9150612001129799385178) (lf 127004935774371) (lf 127004935774371)) (node (lf 15101272279) (lf 8191183112428646236180) (lf 15101272279) (lf 15101272279)) (lf 2056379) (lf 1035953267681312868))) (node (node (node (lf 1253511) (lf 8412499018511429255212) (lf 1253511) (lf 1253511)) (node (lf 12685090981) (lf 1130524463487221792) (lf 12685090981) (lf 12685090981)) (node (lf 123710025212113) (lf 8117504229121800667168) (lf 123710025212113) (lf 123710025212113)) (lf 3473723)) (node (node (lf 1812127763) (lf 9298140893534214635566) (lf 1812127763) (lf 1812127763)) (node (lf 15369576645) (lf 5534662810227242549260) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133264657432618) (lf 1044936275599540280) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707)) (node (node (lf 51131384602653) (lf 1117012562409111628) (lf 51131384602653) (lf 51131384602653)) (node (lf 1761491) (lf 675618013592076302) (lf 1761491) (lf 1761491)) (lf 2056371) (lf 1035930177802911802)) (node (node (lf 3825606697) (lf 9372081019704308629600) (lf 3825606697) (lf 3825606697)) (node (lf 104576584825608357357961242) (lf 8117315072439892623382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140204511772894) (lf 1144052852743716988))) (node (node (node (lf 1812045835) (lf 8265105209906579554348) (lf 1812045835) (lf 1812045835)) (node (lf 11437512784544167936022) (lf 1022424878693253158) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1892579) (lf 936838887815757860) (lf 1892579) (lf 1892579)) (lf 3490135)) (node (node (lf 14429659287) (lf 1035930175722324026) (lf 14429659287) (lf 14429659287)) (node (lf 7047028807) (lf 5903633720499123699724) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 891820483057057854) (lf 8389501029) (lf 8389501029)) (lf 117656804573212)) (node (node (lf 122056529363094) (lf 1144031961552699470) (lf 122056529363094) (lf 122056529363094)) (node (lf 120960776175764) (lf 828740400922951694) (lf 120960776175764) (lf 120960776175764)) (lf 7986798679) (lf 117656804573262)) (node (node (lf 12550774955) (lf 1022424876948422668) (lf 12550774955) (lf 12550774955)) (node (lf 51133398229021) (lf 882787994900611094) (lf 51133398229021) (lf 51133398229021)) (lf 3293449) (lf 1116988373152940060)))) (node (node (node (node (lf 1204363) (lf 136347495546908) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 1130524462681915412) (lf 26941189349391) (lf 26941189349391)) (node (lf 69825364418639) (lf 84666556481562) (lf 69825364418639) (lf 69825364418639)) (lf 3391773)) (node (node (lf 94567664820356) (lf 9298276000423524368428) (lf 94567664820356) (lf 94567664820356)) (node (lf 1548349) (lf 1022424879901212728) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394310) (lf 972868784883220518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383)) (node (node (lf 14563942553) (lf 9150566947541339553850) (lf 14563942553) (lf 14563942553)) (node (lf 14698504387) (lf 6936723446222775697420) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 8191345269503022563398) (lf 1958063) (lf 1958063)) (lf 1035922481221517356)) (node (node (lf 10773096719422698307588) (lf 8486511197877514797142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9076798002144061571222) (lf 720657307461222420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905708339384) (lf 1144034161046044762))) (node (node (node (lf 188423) (lf 1144037459110920220) (lf 188423) (lf 188423)) (node (lf 1369121227708629008) (lf 124804904910874) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53332690018337) (lf 738678303040503840) (lf 53332690018337) (lf 53332690018337)) (lf 3408183)) (node (node (lf 5436088337) (lf 981880382318821422) (lf 5436088337) (lf 5436088337)) (node (lf 12617973920) (lf 1022438074846249028) (lf 12617973920) (lf 12617973920)) (node (lf 16712016073) (lf 118753161887792) (lf 16712016073) (lf 16712016073)) (lf 3252619)) (node (node (lf 51129505521691) (lf 9372062984415078187066) (lf 51129505521691) (lf 51129505521691)) (node (lf 100949364644900102929465358) (lf 990868890009976844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974931) (lf 1135002772535476270)) (node (node (lf 8486285992611741450374) (lf 9298276025712291807322) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 136904298930391) (lf 972858889278570516) (lf 136904298930391) (lf 136904298930391)) (lf 8389369917) (lf 1135032459483644004))) (node (node (node (lf 1253509) (lf 8264979109117012951084) (lf 1253509) (lf 1253509)) (node (lf 103366442500260) (lf 124805575999524) (lf 103366442500260) (lf 103366442500260)) (node (lf 123709890961569) (lf 8191345248612301635616) (lf 123709890961569) (lf 123709890961569)) (lf 3547567)) (node (node (lf 12013723795) (lf 9150593962542034059310) (lf 12013723795) (lf 12013723795)) (node (lf 98530627489893313900199942) (lf 639588117061419020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 8191345261806441168952) (lf 1941707) (lf 1941707)) (lf 3506559)) (node (node (lf 85837127663781805736280084) (lf 1135030259721961548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698602707) (lf 693632412101591054) (lf 14698602707) (lf 14698602707)) (lf 1126035161941164210) (lf 1135009369000722439)) (node (node (lf 12416524455) (lf 9372063008604333998182) (lf 12416524455) (lf 12416524455)) (node (lf 122610379350227) (lf 990874387568001046) (lf 122610379350227) (lf 122610379350227)) (lf 8523849825) (lf 1026915279751708700))) (node (node (node (lf 11476770955) (lf 9371909854331165917228) (lf 11476770955) (lf 11476770955)) (node (lf 1515689) (lf 1022435873809694758) (lf 1515689) (lf 1515689)) (node (lf 57731139018789) (lf 1044925280483262500) (lf 57731139018789) (lf 57731139018789)) (lf 3359067)) (node (node (lf 2214797335) (lf 963872580610670650) (lf 2214797335) (lf 2214797335)) (node (lf 7047159881) (lf 693631311650439180) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 972886377069330494) (lf 8389500973) (lf 8389500973)) (lf 123154362794012)) (node (node (lf 1318945) (lf 1135026961187029070) (lf 1318945) (lf 1318945)) (node (lf 48934106488855) (lf 846754799432466446) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791) (lf 138547525812302)) (node (node (lf 12550758563) (lf 1022439170599796748) (lf 12550758563) (lf 12550758563)) (node (lf 68725987057693) (lf 999881586957074454) (lf 68725987057693) (lf 68725987057693)) (lf 3326221) (lf 1008908577555300380)))) (node (node (node (node (lf 1597603) (lf 1008923970718318620) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 1130494776001740822) (lf 34637770711055) (lf 34637770711055)) (node (lf 17114603743) (lf 8117396139432208695322) (lf 17114603743) (lf 17114603743)) (lf 3244321)) (node (node (lf 96216999387275) (lf 837765193437495342) (lf 96216999387275) (lf 96216999387275)) (node (lf 68723570745373) (lf 124807186726972) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870067985174806694) (lf 8117504232420335550502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 32437539397643) (lf 8486511182484352008250) (lf 32437539397643) (lf 32437539397643)) (node (lf 51132727140365) (lf 76969975087116) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906709713) (lf 8191345279398627213400) (lf 15906709713) (lf 15906709713)) (lf 1144008872278605868)) (node (node (lf 125905692598437) (lf 9371972927815693402198) (lf 125905692598437) (lf 125905692598437)) (node (lf 1777753) (lf 8191075026037589147668) (lf 1777753) (lf 1777753)) (lf 2056315) (lf 1035951068658057312))) (node (node (node (lf 1237127) (lf 1117019159478976540) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 1130524463084568602) (lf 1466531) (lf 1466531)) (node (lf 6510321745) (lf 828750296124882976) (lf 6510321745) (lf 6510321745)) (lf 3522871)) (node (node (lf 14026940559) (lf 1144009971320078382) (lf 14026940559) (lf 14026940559)) (node (lf 4765294659) (lf 1130525565549002822) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 972886377069330480) (lf 893003) (lf 893003)) (lf 3375485)) (node (node (lf 33537051025421) (lf 123151745400908) (lf 33537051025421) (lf 33537051025421)) (node (lf 101553310987325458780586000) (lf 8191327223218675843084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 679987) (lf 102263507484730)) (node (node (lf 1384489) (lf 9150612004428334268512) (lf 1384489) (lf 1384489)) (node (lf 15101272217) (lf 6936669408524805292054) (lf 15101272217) (lf 15101272217)) (lf 139104999932092) (lf 1135033558861054054))) (node (node (node (lf 1384593) (lf 9297996777246626889772) (lf 1384593) (lf 1384593)) (node (lf 103366442385556) (lf 1044959919126413348) (lf 103366442385556) (lf 103366442385556)) (node (lf 8302034753247350751392) (lf 999889283538354212) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 9298185929530488422446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035937878814244998) (lf 5682263784414951669772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958091) (lf 990895278289043516) (lf 1958091) (lf 1958091)) (lf 95666437472284)) (node (node (lf 14966595739) (lf 1135043453861691468) (lf 14966595739) (lf 14966595739)) (node (lf 14832836805) (lf 6125057700878335901710) (lf 14832836805) (lf 14832836805)) (lf 2023543) (lf 119855827861580)) (node (node (lf 15637881001) (lf 1022399588180606988) (lf 15637881001) (lf 15637881001)) (node (lf 9224371956933029675162) (lf 7674674279463350894614) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3416479) (lf 837765192095219740))) (node (node (node (lf 13624369291) (lf 9371927868729675431980) (lf 13624369291) (lf 13624369291)) (node (lf 16711622809) (lf 1130525563401519142) (lf 16711622809) (lf 16711622809)) (node (lf 1062977070778040516) (lf 999890383049981990) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490139)) (node (node (lf 3825410069) (lf 1116994970222968890) (lf 3825410069) (lf 3825410069)) (node (lf 14027399365) (lf 7969687071156861091852) (lf 14027399365) (lf 14027399365)) (node (lf 1941677) (lf 972891874627551294) (lf 1941677) (lf 1941677)) (lf 136348368306204)) (node (node (lf 1297089471455625232) (lf 1144037459110920270) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103367511432038939215151174) (lf 990869989521604622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975) (lf 1008923973335646294)) (node (node (lf 26941055082509) (lf 1022405085873045518) (lf 26941055082509) (lf 26941055082509)) (node (lf 16980386013) (lf 8117540252421261557782) (lf 16980386013) (lf 16980386013)) (lf 3293455) (lf 1135009369000722460))))) (node (node (node (node (node (lf 1204357) (lf 125351037075484) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 137998239252494) (lf 103915460010125) (lf 103915460010125)) (node (lf 69825498701915) (lf 8117288053041151606810) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 42334217805837) (lf 9371954890327439704108) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550600218) (lf 124808529051696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 8117396146029278461990) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 10268893333) (lf 8412679170193105797178) (lf 10268893333) (lf 10268893333)) (node (lf 15638143177) (lf 6936696424625011425292) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 999920069864292414) (lf 7449927759) (lf 7449927759)) (lf 139647037456412)) (node (node (lf 15100813457) (lf 1144050653250650190) (lf 15100813457) (lf 15100813457)) (node (lf 122610110881943) (lf 8117540248023215046670) (lf 122610110881943) (lf 122610110881943)) (lf 8121032761) (lf 1144031962157006934))) (node (node (node (lf 565253) (lf 1117012562409111580) (lf 565253) (lf 565253)) (node (lf 1071952929991475342) (lf 137998776123414) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1144037465621479638) (lf 936833390257618970) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3440943)) (node (node (lf 2214731791) (lf 9150422825756193669166) (lf 2214731791) (lf 2214731791)) (node (lf 16980091053) (lf 124809334456382) (lf 16980091053) (lf 16980091053)) (node (lf 136904835916005) (lf 1044936275599491120) (lf 136904835916005) (lf 136904835916005)) (lf 3285391)) (node (node (lf 12550627467) (lf 9150611983537613340730) (lf 12550627467) (lf 12550627467)) (node (lf 52232238784583) (lf 8117396131735627300876) (lf 52232238784583) (lf 52232238784583)) (lf 15973810384) (lf 981880385204600878)) (node (node (lf 6912598055) (lf 9150593986731289870426) (lf 6912598055) (lf 6912598055)) (node (lf 12691792317210438467608) (lf 999880487445331988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2072827) (lf 1144037459110920199))) (node (node (node (lf 79791760605869320014184452) (lf 1144052852273938460) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416606357) (lf 1022424878290599968) (lf 12416606357) (lf 12416606357)) (node (lf 6510223393) (lf 990879885126254624) (lf 6510223393) (lf 6510223393)) (lf 3359035)) (node (node (lf 1204243) (lf 8265123225404600696878) (lf 1204243) (lf 1204243)) (node (lf 11953832472922519257092) (lf 1130525567025397852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 972878680487870520) (lf 811083) (lf 811083)) (lf 3506557)) (node (node (lf 51129505521685) (lf 1135024762163740748) (lf 51129505521685) (lf 51129505521685)) (node (lf 1728595) (lf 8117234003248553295886) (lf 1728595) (lf 1728595)) (lf 2023603) (lf 1008908580172857402)) (node (node (lf 3288670245) (lf 9371981940512506298464) (lf 3288670245) (lf 3288670245)) (node (lf 52233044189211) (lf 6936723451720333836310) (lf 52233044189211) (lf 52233044189211)) (lf 8523604031) (lf 1144050653250650117))) (node (node (node (lf 7379454317793767374980) (lf 1026915279751987244) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 4228177943) (lf 1022420480646676518) (lf 4228177943) (lf 4228177943)) (node (lf 827491) (lf 846766894060372004) (lf 827491) (lf 827491)) (lf 3244369)) (node (node (lf 1253525) (lf 9372080992216517935150) (lf 1253525) (lf 1253525)) (node (lf 4899528773) (lf 8117234002149041668108) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 8117540273311982485564) (lf 1663147) (lf 1663147)) (lf 9060319260)) (node (node (lf 14966546575) (lf 1026938369496236110) (lf 14966546575) (lf 14966546575)) (node (lf 120960776290452) (lf 78069486714894) (lf 120960776290452) (lf 120960776290452)) (lf 8523800679) (lf 138547391594572)) (node (node (lf 3959808043) (lf 1022418279878557708) (lf 3959808043) (lf 3959808043)) (node (lf 68725987057755) (lf 7969840199041750106134) (lf 68725987057755) (lf 68725987057755)) (lf 3178761) (lf 1008901980485435420)))) (node (node (node (node (lf 1204359) (lf 117653516173340) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1022401787740766228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909938767) (lf 747682204699901978) (lf 52232909938767) (lf 52232909938767)) (lf 3293463)) (node (node (lf 774698310208405636) (lf 9371972904725949218860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1126003273486450842) (lf 1022420481854636088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108203214782563297027211302) (lf 8191201136722760400934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359079)) (node (node (lf 12416393365) (lf 9371909862027747311674) (lf 12416393365) (lf 12416393365)) (node (lf 5167996995) (lf 8191075021639542636556) (lf 5167996995) (lf 5167996995)) (node (lf 7449731119) (lf 8560262135479863541828) (lf 7449731119) (lf 7449731119)) (lf 1008900883457245228)) (node (node (lf 8338730055520019054755) (lf 9150566962934502342742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 135804116066455) (lf 693635710636474388) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369) (lf 1035947770123173978))) (node (node (node (lf 1613957) (lf 1035951066443415580) (lf 1613957) (lf 1613957)) (node (lf 26941189365801) (lf 1022438071759241238) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690051105) (lf 8117459189826991996954) (lf 53332690051105) (lf 53332690051105)) (lf 3211569)) (node (node (lf 3288473613) (lf 981880382318805038) (lf 3288473613) (lf 3288473613)) (node (lf 8523341871) (lf 1022425980218163268) (lf 8523341871) (lf 8523341871)) (node (lf 16712016101) (lf 107756703432752) (lf 16712016101) (lf 16712016101)) (lf 3424627)) (node (node (lf 18143888236565) (lf 9298194943326812946490) (lf 18143888236565) (lf 18143888236565)) (node (lf 43435743043599) (lf 8191201122429109239820) (lf 43435743043599) (lf 43435743043599)) (lf 958547) (lf 1026916381478387758)) (node (node (lf 127005338443943) (lf 9298185953719744233562) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564384969) (lf 846758097967349780) (lf 14564384969) (lf 14564384969)) (lf 2072701) (lf 1117018060839911524))) (node (node (node (lf 1384583) (lf 9150368781461153497132) (lf 1384583) (lf 1384583)) (node (lf 12685090965) (lf 1022439171941974048) (lf 12685090965) (lf 12685090965)) (node (lf 123710025179345) (lf 8191291205416773091360) (lf 123710025179345) (lf 123710025179345)) (lf 3506491)) (node (node (lf 10134659219) (lf 9371927869829187059758) (lf 10134659219) (lf 10134659219)) (node (lf 1026930679425286276) (lf 5682236762817187397644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 8117450199120411656248) (lf 1958125) (lf 1958125)) (lf 3408255)) (node (node (lf 33537050976269) (lf 1135026961187029068) (lf 33537050976269) (lf 33537050976269)) (node (lf 1794259) (lf 7305586271203111387150) (lf 1794259) (lf 1794259)) (lf 1859795) (lf 1035930177937129530)) (node (node (lf 7046832169) (lf 9371981942711529554020) (lf 7046832169) (lf 7046832169)) (node (lf 104576584825608357357895706) (lf 8191102048734865047574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140204511707358) (lf 1144052852877934716))) (node (node (node (lf 1812062219) (lf 8412679162496524402732) (lf 1812062219) (lf 1812062219)) (node (lf 1515577) (lf 1022425978204897318) (lf 1515577) (lf 1515577)) (node (lf 1859779) (lf 972867685371592740) (lf 1859779) (lf 1859779)) (lf 3178841)) (node (node (lf 14429642899) (lf 1116994970222952506) (lf 14429642899) (lf 14429642899)) (node (lf 5436416069) (lf 8117243009348296425484) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 972885277557686334) (lf 7315693645) (lf 7315693645)) (lf 119855693643804)) (node (node (lf 122056529363086) (lf 1008926169741606990) (lf 122056529363086) (lf 122056529363086)) (node (lf 1761367) (lf 7305739393590442262542) (lf 1761367) (lf 1761367)) (lf 974951) (lf 123154362794062)) (node (node (lf 11745452195) (lf 1022425976460066828) (lf 11745452195) (lf 11745452195)) (node (lf 68725718605853) (lf 936831191234363414) (lf 68725718605853) (lf 68725718605853)) (lf 3326217) (lf 1135002771930857500)))) (node (node (node (node (lf 1335435) (lf 138546787237916) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 1022439171136667668) (lf 34637904994343) (lf 34637904994343)) (node (lf 12913288357932669026382) (lf 990876586591256602) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3490077)) (node (node (lf 1171471) (lf 9372062976718496792620) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 1130512370469748792) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266394278) (lf 990883183661137958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506535)) (node (node (lf 14564139161) (lf 9298140900131284402234) (lf 14564139161) (lf 14564139161)) (node (lf 14698504331) (lf 747674508118507532) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 8117540284307098763344) (lf 17114718439) (lf 17114718439)) (lf 1116987274514333740)) (node (node (lf 11342749859) (lf 9150593984532266614870) (lf 11342749859) (lf 11342749859)) (node (lf 9076770979996205891734) (lf 6789122476433113088020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905708208312) (lf 1144034161180262490))) (node (node (node (lf 319495) (lf 1117018059967332380) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 846761398985261082) (lf 1466419) (lf 1466419)) (node (lf 6510338129) (lf 6789140497428692369440) (lf 6510338129) (lf 6510338129)) (lf 3424567)) (node (node (lf 5436219409) (lf 1008901980485697582) (lf 5436219409) (lf 5436219409)) (node (lf 1540256) (lf 1022439174357893188) (lf 1540256) (lf 1540256)) (node (lf 16712016041) (lf 120952453578800) (lf 16712016041) (lf 16712016041)) (lf 3449251)) (node (node (lf 15944730714125) (lf 9372080998813587701818) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644899552838074382) (lf 999876089398935564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 974899) (lf 1135002772669693998)) (node (node (lf 1035920284480454790) (lf 9372063002007264231514) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 136903762043081) (lf 990873288056487956) (lf 136903762043081) (lf 136903762043081)) (lf 114852565098911132447113276) (lf 1144039658604183652))) (node (node (node (lf 1384581) (lf 8412553061706957799468) (lf 1384581) (lf 1384581)) (node (lf 103366442500244) (lf 1022418281489170468) (lf 103366442500244) (lf 103366442500244)) (node (lf 123709890896033) (lf 7305658340891777351716) (lf 123709890896033) (lf 123709890896033)) (lf 3342661)) (node (node (lf 14161207443) (lf 9298167915131978907694) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 8117206980551277395980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 8560280143281303289912) (lf 1941675) (lf 1941675)) (lf 3539327)) (node (node (lf 85837127663781805736230924) (lf 1144037459110920268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698569923) (lf 8117261024846317568014) (lf 14698569923) (lf 14698569923)) (lf 8389599349) (lf 1135009369739460666)) (node (node (lf 15637749927) (lf 9372081023002843512934) (lf 15637749927) (lf 15637749927)) (node (lf 122610379350219) (lf 999881586956959766) (lf 122610379350219) (lf 122610379350219)) (lf 8523817057) (lf 1116987273641295900))) (node (node (node (lf 13624254603) (lf 8265123224305089069100) (lf 13624254603) (lf 13624254603)) (node (lf 1515673) (lf 1130522264866586662) (lf 1515673) (lf 1515673)) (node (lf 107598678076773038304280644) (lf 828753594659766310) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391835)) (node (node (lf 3825410071) (lf 981886979388588090) (lf 3825410071) (lf 3825410071)) (node (lf 14027399367) (lf 6789095450437302304780) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 990900775847247934) (lf 7315497005) (lf 7315497005)) (lf 125353251864604)) (node (node (lf 10625756950164750401552) (lf 1144034160575987790) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 52232641470535) (lf 8117414147233648443406) (lf 52232641470535) (lf 52232641470535)) (lf 16712130775) (lf 139646903238734)) (node (node (lf 6862972516324592599178) (lf 1130525561656688652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725718491165) (lf 8117450180428713984022) (lf 68725718491165) (lf 68725718491165)) (lf 3162383) (lf 1026922976333217820)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117010363385823260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 124804636475414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 140202699612375) (lf 8191183115727181119514) (lf 140202699612375) (lf 140202699612375)) (lf 3195173)) (node (node (lf 11745239183) (lf 7896044228741662457902) (lf 11745239183) (lf 11745239183)) (node (lf 1548475) (lf 1022424880169648188) (lf 1548475) (lf 1548475)) (node (lf 1908841) (lf 101159230963760) (lf 1908841) (lf 1908841)) (lf 3441003)) (node (node (lf 50031738724379) (lf 9150593969139103825978) (lf 50031738724379) (lf 50031738724379)) (node (lf 51132458639373) (lf 972854491231944716) (lf 51132458639373) (lf 51132458639373)) (lf 130857723298000) (lf 837765197128482862)) (node (node (lf 15369314469) (lf 9298276023513268551766) (lf 15369314469) (lf 15369314469)) (node (lf 53332287348809) (lf 747678906165018644) (lf 53332287348809) (lf 53332287348809)) (lf 1024123) (lf 1135030260326170720))) (node (node (node (lf 1368199) (lf 1135033558256893980) (lf 1368199) (lf 1368199)) (node (lf 1466515) (lf 1022439171539320858) (lf 1466515) (lf 1466515)) (node (lf 6510321697) (lf 990879885126139936) (lf 6510321697) (lf 6510321697)) (lf 3178809)) (node (node (lf 10805715085) (lf 8043744282121173909550) (lf 10805715085) (lf 10805715085)) (node (lf 13624729795) (lf 1044959921408114758) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 990910671452045360) (lf 892971) (lf 892971)) (lf 3391869)) (node (node (lf 51129237069837) (lf 138546787237964) (lf 51129237069837) (lf 51129237069837)) (node (lf 12396576851988690042896) (lf 8191345237617185357836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 111830139851395718072385586) (lf 102263641718842)) (node (node (lf 2751782949) (lf 9298185957018279116896) (lf 2751782949) (lf 2751782949)) (node (lf 16711884953) (lf 8117261029244364079126) (lf 16711884953) (lf 16711884953)) (lf 1139548160517701820) (lf 1135033558995271782))) (node (node (node (lf 1646737) (lf 9371783753541599313964) (lf 1646737) (lf 1646737)) (node (lf 3825623063) (lf 124805710217254) (lf 3825623063) (lf 3825623063)) (node (lf 1013431976714764448) (lf 1044925280483147812) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375437)) (node (node (lf 1220629) (lf 9371972905825460846638) (lf 1220629) (lf 1220629)) (node (lf 8486466154191170060422) (lf 5903624713299868942348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 999902477678002236) (lf 1958059) (lf 1958059)) (lf 95666571690012)) (node (node (lf 10805764239) (lf 1144050653250650188) (lf 10805764239) (lf 10805764239)) (node (lf 14832836757) (lf 7305649321597894688782) (lf 14832836757) (lf 14832836757)) (lf 8523817079) (lf 123154228576332)) (node (node (lf 1044936279962468516) (lf 1022401787203895308) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9224362949183415074970) (lf 8117396137233185439766) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3482023) (lf 95662612267036))) (node (node (node (lf 7453250302387237781643) (lf 8412724198492798189612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1531963) (lf 124806918242352) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040484) (lf 1044926379994775590) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539291)) (node (node (lf 5972893717) (lf 1135009369000886330) (lf 5972893717) (lf 5972893717)) (node (lf 14564270277) (lf 8117261023746805940236) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 999913472794427454) (lf 16980484325) (lf 16980484325)) (lf 136348502523932)) (node (node (lf 1319065) (lf 1135032458745249870) (lf 1319065) (lf 1319065)) (node (lf 103367511432038389123694614) (lf 999877188910563342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1144050661371723990) (lf 1026938371710943318)) (node (node (lf 33538393350157) (lf 1022408384407977998) (lf 33538393350157) (lf 33538393350157)) (node (lf 138553499295962) (lf 8191345243114743496726) (lf 138553499295962) (lf 138553499295962)) (lf 3326223) (lf 1144016568389681180))))) (node (node (node (node (node (lf 1335429) (lf 136347495530524) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 1022424877082640398) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53332690001999) (lf 8191075029336124031002) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 80999653353768227677749252) (lf 8486529189186280128556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94905178115550791936065562) (lf 124809065988144) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731273252903) (lf 8560118003799113007142) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 10805780631) (lf 8486466146488078221370) (lf 10805780631) (lf 10805780631)) (node (lf 8560262142083443769540) (lf 720652910354235404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 1044956066809086014) (lf 7449927727) (lf 7449927727)) (lf 783720902088310828)) (node (node (lf 2617548835) (lf 1144052852273938510) (lf 2617548835) (lf 2617548835)) (node (lf 119311441649815) (lf 8117243013746342936596) (lf 119311441649815) (lf 119311441649815)) (lf 8120901689) (lf 1008926172358901850))) (node (node (node (lf 1155205) (lf 1135026961187029020) (lf 1155205) (lf 1155205)) (node (lf 130853629149326) (lf 1022424877619511318) (lf 130853629149326) (lf 130853629149326)) (node (lf 1843297) (lf 972862187813453850) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 3288473615) (lf 9297996778346138517550) (lf 3288473615) (lf 3288473615)) (node (lf 4228341807) (lf 138003473989694) (lf 4228341807) (lf 4228341807)) (node (lf 16712016103) (lf 103358254252080) (lf 16712016103) (lf 16712016103)) (lf 3482023)) (node (node (lf 14698111115) (lf 9298185936127558189114) (lf 14698111115) (lf 14698111115)) (node (lf 44535523106831) (lf 8191183108030599725068) (lf 44535523106831) (lf 44535523106831)) (lf 15839592656) (lf 981880385338818606)) (node (node (lf 88859811084653856798556166) (lf 9298167939321234718810) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12691900403601495359512) (lf 828743699457835028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2089211) (lf 1144037459715145824))) (node (node (node (lf 1106053) (lf 6862972516317008347180) (lf 1106053) (lf 1106053)) (node (lf 12685041813) (lf 1022425977802244128) (lf 12685041813) (lf 12685041813)) (node (lf 106389051217826615441096736) (lf 999887084515213344) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3391803)) (node (node (lf 1543675923) (lf 8412697177994545545262) (lf 1543675923) (lf 1543675923)) (node (lf 11953940561512800755716) (lf 1044959922884509788) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811051) (lf 990893079265787960) (lf 811051) (lf 811051)) (lf 3539325)) (node (node (lf 33537319477261) (lf 1144031961552699468) (lf 33537319477261) (lf 33537319477261)) (node (lf 6107619411) (lf 8191020979543525720078) (lf 6107619411) (lf 6107619411)) (lf 2056419) (lf 1026922978548154426)) (node (node (lf 3825541157) (lf 9298276029010826690656) (lf 3825541157) (lf 3825541157)) (node (lf 52232909905995) (lf 747680005676646422) (lf 52232909905995) (lf 52232909905995)) (lf 115457101795695841518534718) (lf 1144050653720461432))) (node (node (node (lf 1138699) (lf 1135001672419491884) (lf 1138699) (lf 1138699)) (node (lf 11437512784544570687526) (lf 124805710331942) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 843875) (lf 8117414159328276348964) (lf 843875) (lf 843875)) (lf 3342673)) (node (node (lf 1237015) (lf 102259816497210) (lf 1237015) (lf 1237015)) (node (lf 5436416071) (lf 8191020978444014092300) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 8191327249606954909756) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 9060335644)) (node (node (lf 14966513807) (lf 1117010363385823310) (lf 14966513807) (lf 14966513807)) (node (lf 118761350267028) (lf 990869989521489934) (lf 118761350267028) (lf 118761350267028)) (lf 8523800663) (lf 138547525812300)) (node (node (lf 11745468587) (lf 846753702403866636) (lf 11745468587) (lf 11745468587)) (node (lf 53332555816989) (lf 8117414151631694954518) (lf 53332555816989) (lf 53332555816989)) (lf 3227913) (lf 1026916379263352860)))) (node (node (node (node (lf 1335431) (lf 119852807864348) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 1022405086275698708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 69825364451415) (lf 8117315074638915878938) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 79174300680324) (lf 9150620983040286703660) (lf 79174300680324) (lf 79174300680324)) (node (lf 9224218816401005428890) (lf 124806918291512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805324288167) (lf 891803990382592038) (lf 135805324288167) (lf 135805324288167)) (lf 3408231)) (node (node (lf 14563877013) (lf 8265123232001670463546) (lf 14563877013) (lf 14563877013)) (node (lf 6107537483) (lf 7231862344203410636812) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 8117540278809540624454) (lf 1958119) (lf 1958119)) (lf 1026915281966759980)) (node (node (lf 1351717) (lf 9298140915524447191126) (lf 1351717) (lf 1351717)) (node (lf 9076798002144061571270) (lf 8117261028144852451348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136904835801273) (lf 1117012563281772634))) (node (node (node (lf 1105927) (lf 1117015860944044060) (lf 1105927) (lf 1105927)) (node (lf 26941189365777) (lf 1130525562327777302) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332690018385) (lf 8117540254620284813338) (lf 53332690018385) (lf 53332690018385)) (lf 3244337)) (node (node (lf 5435957261) (lf 1144009971320061998) (lf 5435957261) (lf 5435957261)) (node (lf 12685090977) (lf 1022431477776384068) (lf 12685090977) (lf 12685090977)) (node (lf 15638241481) (lf 108856349278256) (lf 15638241481) (lf 15638241481)) (lf 3473779)) (node (node (lf 18143888236557) (lf 9371981919621785370682) (lf 18143888236557) (lf 18143888236557)) (node (lf 52232104501263) (lf 936825693676224524) (lf 52232104501263) (lf 52232104501263)) (lf 958515) (lf 1026916381612605486)) (node (node (lf 127005338427555) (lf 9371972930014716657754) (lf 127005338427555) (lf 127005338427555)) (node (lf 16711885015) (lf 8117414150532183326740) (lf 16711885015) (lf 16711885015)) (lf 8389566573) (lf 1117018059967332359))) (node (node (node (lf 1646727) (lf 9371729710346070769708) (lf 1646727) (lf 1646727)) (node (lf 12416491669) (lf 1130525562998865952) (lf 12416491669) (lf 12416491669)) (node (lf 123710025179297) (lf 8117540257918819696672) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)) (node (node (lf 10403094675) (lf 8412724199592309817390) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 5903597691702104670220) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 8117504242315940200504) (lf 1941731) (lf 1941731)) (lf 3441023)) (node (node (lf 51129237020685) (lf 1144034160575987788) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 8117243010447808053262) (lf 1728707) (lf 1728707)) (lf 1859763) (lf 1116994971095728186)) (node (node (lf 7046897705) (lf 9372063007504822370404) (lf 7046897705) (lf 7046897705)) (node (lf 104576584816600607743361050) (lf 82467533226006) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1148555360443678942) (lf 94563100622876))) (node (node (node (lf 9597722763) (lf 9150548925446248644652) (lf 9597722763) (lf 9597722763)) (node (lf 8120639513) (lf 1130512369261789222) (lf 8120639513) (lf 8120639513)) (node (lf 1859747) (lf 990882084149510180) (lf 1859747) (lf 1859747)) (lf 3227993)) (node (node (lf 963853893275631750) (lf 1135009369000869946) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7047028805) (lf 8191029985643268849676) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 990899676335603774) (lf 7315693613) (lf 7315693613)) (lf 119855827861532)) (node (node (lf 122056529330318) (lf 1026940568519524430) (lf 122056529330318) (lf 122056529330318)) (node (lf 52232775721031) (lf 7969822180245194080270) (lf 52232775721031) (lf 52232775721031)) (lf 974935) (lf 125353251864654)) (node (node (lf 12550791339) (lf 1022431474018287628) (lf 12550791339) (lf 12550791339)) (node (lf 68725987057741) (lf 972859988790198294) (lf 68725987057741) (lf 68725987057741)) (lf 3195149) (lf 1144009971319816220)))) (node (node (node (node (lf 1597579) (lf 139646433083420) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1022405086409916438) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101321435) (lf 999883785980215322) (lf 15101321435) (lf 15101321435)) (lf 3178785)) (node (node (lf 9961448974183116652550) (lf 9372080991117006307372) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 68723570860077) (lf 1022438074040942648) (lf 68723570860077) (lf 68723570860077)) (node (lf 8781695141208057757862) (lf 999890383050096678) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539303)) (node (node (lf 7969822190145161576596) (lf 9371927876426256826426) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 51132458688581) (lf 8117315066942334484492) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 8191327260602071187536) (lf 16040911023) (lf 16040911023)) (lf 1135001673023848492)) (node (node (lf 11611185315) (lf 9298167937122211463254) (lf 11611185315) (lf 11611185315)) (node (lf 9076798002144061472918) (lf 720657308400746516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531562716496056) (lf 1026943869269082208))) (node (node (node (lf 581639) (lf 1135032458745249820) (lf 581639) (lf 581639)) (node (lf 483379) (lf 137999044558874) (lf 483379) (lf 483379)) (node (lf 6510338081) (lf 8117306070738196004896) (lf 6510338081) (lf 6510338081)) (lf 3473719)) (node (node (lf 9731956877) (lf 1116988373153202222) (lf 9731956877) (lf 9731956877)) (node (lf 1507488) (lf 1044959921273897028) (lf 1507488) (lf 1507488)) (node (lf 9150634525732254580904) (lf 122052099424304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3187075)) (node (node (lf 33537051025429) (lf 117653516173388) (lf 33537051025429) (lf 33537051025429)) (node (lf 1712209) (lf 1044912086343729164) (lf 1712209) (lf 1712209)) (lf 811091) (lf 1144009971790233646)) (node (node (lf 1035923583082487942) (lf 9372081016405773746266) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101272265) (lf 999880487445446676) (lf 15101272265) (lf 15101272265)) (lf 139105000063196) (lf 1144039658738401380))) (node (node (node (lf 1646725) (lf 8486340038001930223660) (lf 1646725) (lf 1646725)) (node (lf 101167016476820) (lf 1022424878559035428) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709622460577) (lf 8560036937906308562980) (lf 123709622460577) (lf 123709622460577)) (lf 3162439)) (node (node (lf 12013756563) (lf 9371954891426951331886) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821735768226848774) (lf 8190993956846249820172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 882808885621538876) (lf 1958115) (lf 1958115)) (lf 138547525812229)) (node (node (lf 10805797015) (lf 1135032458745249868) (lf 10805797015) (lf 10805797015)) (node (lf 14698569875) (lf 8191048001141289992206) (lf 14698569875) (lf 14698569875)) (lf 8121131109) (lf 1144016568860000314)) (node (node (lf 12416524453) (lf 1022395190134030348) (lf 12416524453) (lf 12416524453)) (node (lf 122610379350171) (lf 6936804516513626652694) (lf 122610379350171) (lf 122610379350171)) (lf 8389599329) (lf 1135001672419213340))) (node (node (node (lf 10403045515) (lf 8412697176895033917484) (lf 10403045515) (lf 10403045515)) (node (lf 2039993) (lf 1022438072832983078) (lf 2039993) (lf 2039993)) (node (lf 107598678076773038304280612) (lf 91263626248230) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440987)) (node (node (lf 5972893719) (lf 1008908577555464250) (lf 5972893719) (lf 5972893719)) (node (lf 14564270279) (lf 6936669403027247153164) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 999907975236206654) (lf 1941733) (lf 1941733)) (lf 126452763508764)) (node (node (lf 1297089471455658008) (lf 1117015860944044110) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 47834326425623) (lf 8191201123528620867598) (lf 47834326425623) (lf 47834326425623)) (lf 17114783975) (lf 139647037456462)) (node (node (lf 1417261) (lf 1044912086344032268) (lf 1417261) (lf 1417261)) (node (lf 15101305051) (lf 8117459187627968741398) (lf 15101305051) (lf 15101305051)) (lf 3211535) (lf 1035930175722176540)))) (node (node (node (node (lf 106501) (lf 1135024762163740700) (lf 106501) (lf 106501)) (node (lf 91277957943849737030778894) (lf 137998776008726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14967070935) (lf 846761396502233114) (lf 14967070935) (lf 14967070935)) (lf 3326247)) (node (node (lf 783705509597364358) (lf 8043618181331607306286) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16980091067) (lf 124807723647038) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755045) (lf 972878680487821360) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 10404368996933625331722) (lf 9298167921729048674362) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 100344827939109294114947140) (lf 990868890009862156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15973843176) (lf 837765197262700590)) (node (node (lf 15369347237) (lf 9372062999808240975958) (lf 15369347237) (lf 15369347237)) (node (lf 66526963769431) (lf 8117315071340380995604) (lf 66526963769431) (lf 66526963769431)) (lf 1040507) (lf 1135030260460388448))) (node (node (node (lf 1630343) (lf 1144040757645852700) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 124805307564064) (lf 12550824099) (lf 12550824099)) (node (lf 6510288977) (lf 8117396142730743578656) (lf 6510288977) (lf 6510288977)) (lf 3227961)) (node (node (lf 14026940557) (lf 8265105211006091182126) (lf 14026940557) (lf 14026940557)) (node (lf 8338874188302428700867) (lf 1022438075651555408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 846777889176649784) (lf 909411) (lf 909411)) (lf 3416479)) (node (node (lf 51131384569883) (lf 139646433083468) (lf 51131384569883) (lf 51131384569883)) (node (lf 15101206729) (lf 5903624714399380570126) (lf 15101206729) (lf 15101206729)) (lf 2056439) (lf 963872583899070522)) (node (node (lf 3288670247) (lf 9371972933313251541088) (lf 3288670247) (lf 3288670247)) (node (lf 136904298930329) (lf 8117288050842128351254) (lf 136904298930329) (lf 136904298930329)) (lf 2089087) (lf 1144040758250029158))) (node (node (node (lf 1384601) (lf 1008900880974053420) (lf 1384601) (lf 1384601)) (node (lf 4228325415) (lf 137999849750566) (lf 4228325415) (lf 4228325415)) (node (lf 1013431976714698912) (lf 828752495550857252) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457357)) (node (node (lf 10182728842672787832836) (lf 9298194936729743179822) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1035945575462789254) (lf 666609713886167052) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859787) (lf 1044938474622795836) (lf 1859787) (lf 1859787)) (lf 102263507337244)) (node (node (lf 14966595735) (lf 1144052852273938508) (lf 14966595735) (lf 14966595735)) (node (lf 14564237461) (lf 747675607630135310) (lf 14564237461) (lf 14564237461)) (lf 8121147495) (lf 123154362794060)) (node (node (lf 1400875) (lf 1022405085738827788) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 8191183113528157863958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795) (lf 95662746484764))) (node (node (node (lf 1155085) (lf 8486511174787770613804) (lf 1155085) (lf 1155085)) (node (lf 34638710399003) (lf 16844832816) (lf 34638710399003) (lf 34638710399003)) (node (lf 8707908163813707907236) (lf 6936804525309719674918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277151)) (node (node (lf 3825475609) (lf 1144016568389845050) (lf 3825475609) (lf 3825475609)) (node (lf 15638012101) (lf 8191048000041778364428) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 990910671452045374) (lf 15906676909) (lf 15906676909)) (lf 138547391594524)) (node (node (lf 1319057) (lf 1144039658134208590) (lf 1319057) (lf 1319057)) (node (lf 122610110882003) (lf 7305793436785970806798) (lf 122610110882003) (lf 122610110882003)) (lf 2039929) (lf 1117010364258517078)) (node (node (lf 33538124849165) (lf 1130494775464869902) (lf 33538124849165) (lf 33538124849165)) (node (lf 1826911) (lf 8560280124589605617686) (lf 1826911) (lf 1826911)) (lf 3178773) (lf 5235114012))))))
set_option maxRecDepth 524288 in
private def p19653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97435f86b50d361aac36784cb0a7a0d1c1e385c70f0936de3df85d30f3536d61f483e50ebd36ce2d485a70f0e174c3ca4db18e72174c3954d53818e03a253fc5a714fe2b165628401080610144b54ac5958a25ec2068998958b103c208896294ff16a42d38a7f13522a8e4b68413131129fe2d485a70c7e28164c8840712e918fe204840b12c118be55484b511b6136429182771409186631f862e8bdf18642f74a4b877e28261a08064940b14fc2ca8a0909c6136453f82b7022603040328039007a089c5028a69042e1cd2504ca4b1412019408982b694eb293c49a82ad114d293e15482a711c9292e2d385ab0f9a0aa43aa46358d6a18d2521c6b5146f1ab429e466f8d6619ba2fac6b70be927464e88db5131d2746207841312e526b66d3864a92cb1ae42f7472f89b226b439748db8a7e1364259851d0f670c042c8472f84ee1cba3ccc0c100c91cbe39788db0a7e164c25a84b309b2148c3d9879902e60ae23d9c7b10f66019406082b891b71cbc13d853f0b2a044c15c472f8a7e1cbc2ca83bd12ca1cbc4e888db09b2148c3ccc53f0b2612cc25a85950f32282606082b68f3316a42d38a130f16174c3a483b308ae11343cc8a4e92cb05cc39782b68f6f1364291478b8f161e240324799881e10444b247498f2e1e64032472f93a2236c55481db0966129c2c7827b0e9216a42cd84e309b216ac29187b70ba628246a9872f04461e243a387a90e5a0aa40f281a5146d282627184d90b5601241a080bb158a089c53f8a05036e233c10b8a688f6f169c27184d90f6e284c1a080bb137e089c22181b711ba2824551821b14e91d2613d8aa90966076c4e888db0b4e138c26c85ab055e290c29187491252284c05d82a7044e23723a4ca430b5216ac2e985c5149e2b141a0844b0e92292c3c483e90ec12b161548918946f159428187610ede13c418786228e5f1364271822300ca1d2401c872f14fe29a410b8a048c6734ac31947498b4e09ec50985ab0d5228dc3a482ab0e5d17a602285e90ce119962f386b30cc92aa626c851e946f138c26c8d5900ca00e41154a138f6a1edc03249d189b226b6256851e92af02ec03248db91b616a44d685ab124e20dc08e85a713a20aa451b467b8ace103c1a383cb0cf61a1432686d3050a130c2e348db92ae236c2d489ad0b4e2744554841112f9236e4ab88db09b2056c5218a130896148a509c5a90b4e26f42218aa313e30ebc21249578b56249c2d382a913a1236e2d489ad0b56249c41b811d0b4e274427184d912ae26f420283e7158a28ec55382ab11b6059411349578b5226b42d58927106e04743d885a713a2138c26c895707d628ec6d889f1142601dc6d98aa69b6b10444b44db3855636bc46d4a138b5216ac09580cf14260504525815b158a17145534db180e2148c1a0808e9b5f144c1134dad850a36b41e84d4b8b4e352a6d6c64f0ca619f26d5c5a70aee14542e44d6f8b5235ba6b6c5a51ad9364e6c985c88cd31ad43344d1d869a3472331c6850cc535262d1811d07d635226d4c6530c9d18de31b8da78d4e1a4a6d2c41b1a4935ce2d182a91ae5368e69d86ba9b430d1c20083c89af3119c6bc4d9f89be15341ee4d9d85a212226cdc2ff00c9183e35b860e9b3317a4022463f8d6618fa321c6810c85365e0c082b49b2b16ac2e64d938a8a0a2a6c6c3fb1b19364628985229b1b0a7c6c64d8f8d3e132a6c6c5ab0b751af628982228bb7176c35e46738d9619ca2e6c5110b991a6627c85b886a304ec59a434f869e0d4400e43978b56173a148c5ab05210e461cb854307211236233848c8c8f13e432345e38bc61a642654d8b883211826c4c5b509961aec36586989b0f128c28f45df8bbe19ea6c2c6bf0ce9360e18a8313003934e669c86749b0335ec3674d7f88da11bc00e4d7d86a6107c1ef465f8d4e197a0e4c1cf0392317a323c5ab053e16e2314c1ef044d188e23384cb0d36176c311868f0d9a087c246832f0b8d177623386470c96176c2ee86230d1e1a7c10f848d065a132a2f0c5e10c5118963128d7b8d6a1a42693cd27099535e6168848c9ad3171c6b4821c9aef0f346bac4cb0cf21a9c34f4d2d9a5a171a6b9c237050135c60f28237051135be1fc85b69adb0fec2db465d87920c8433986cb0cb935ae33986cb0d75189e35386269ad3189c35386d09acf06c428b81b49acb00f40d885171aa9358e02286410bd31a942f446198d7218626b0c35307b5357e11c828a86ff0dfc1c185529abb00a408680649ab706240d04d59807a074c0324d57807e0be40324205840a0236013808c8c3b1ae430e4d51807a35426aac1d1007a06240da4d53807a074c6a8c1b5000e019232bc6b70cad353e2d385711a9535362ce86450c9a178c2ef86bb0cf60f2c1e6852d097616d26a5c5190b913526143853b079d351e2d284fd0b711aa613c827b00c912e625c85b50d76178c32286a90502131c29e44b9897212f429e82810d5a1ad43244d4587ee350e1dc845c9a8334a426483229a7f15d41da838e9a7b048c093801c9a771b2c3224d398bb61b3269bc3391a6b0c2c1904d2989ea34a2696cd2d050934ce11c82589a6311a423d4d2f84ee0952696c6cd1a571afc3234d29810a080a693c6bf0d3534962d385cc9a4708dc1434d218d961b2268fc2bd05c134761fc83d88663101c18582d10661) (ReplayFast.packedGroup 6 0x1b542e346758d9a1afc33a83d08503168c14042898b460a22141c5a305050a1e2d182868b6b16742da45c78b3e171a1e6c5a107990f462d083d0879316841e443cb8b420f2a1e7c5a1079d11de2328476857b00fc15e46238b4e188a2eec5a70bb91ade23586b6842716941094c5583ce36ba2e6c5a70b991a662d2869896b707446b24b47807a359a589c5a91af92b5e2d48d60957716ac6af4aa983a2356a0d8c03d036106ce01e81b2836b00f40da41b9807a06e216ec03f05b90b8601f82e085b700fc16d42df807e0b7a54cc03f1a3d172e2d385ca8b93169c2e445cf8b4e173a0dbc03d036d068601581a087b716a41ed43df8b520f7a1ecc5a907b10f762d483dc951716a468e45bb8b4a16ea048c0270121023e013808e831b11bc0c642bf88da0afa04fc039013d126e235849a81df00ec0774093804e024a23ec46908f912062348480893311ac24c449788d6125a24ac46b0929124e2358492859b00b4166428b8b560a2a146c5ab05190a3e2d5828e88ff11a423f448388d2120a2dec5a50b7916e62d285b88b6f16942db447b89ee11ea4fcc4fb13f129fe2d48d9e91b7134426688da94f70ee42cc4a6f8b4e236e2b885c881b7154c06d876f89c2137c03e8d7e8e27140c24542bd857a0b6a385c5410b211b2601c803d04491ad601f83908d5b1ab4205840912d11ab64bc8413132d1a7e2ba83af0b2919165998bb502823112244c12d02822bf21bacb07172e053c622432d96fa33f41938cf686572d5c5a3813515ad011e0158029008e0a4c18bc27704b5011e109805700aa01440298047090a129c18b849d1a9e27e4196859d005a11ec13b870d046a15142a8859506ea13cc19584f300a2015402980571aa2353c28985590912078c34f8d730ab21674014802d0c8a1b2c35d8a988d3f167438186930b6a1aec3658645050e046408e822904460adc3c984e502c20f7a349c029005a2a2a244c05700aa014402983171a9e1d5c014802d0cca29fa1bac59d005a11ec38987090e1e1c6c23385650a06156415488db0d861b0435d86a70d6a1b2c34986ad0d92122429e85c706ea1a441d9870a86571d1c3d487b503c60aa42b68d7308ce140c325864f0d4e194c349869f0daa122426585c706561dba46dc02d08f61c3c275859d0b6a29ec34843178a2607bc6a88222808f0cb4016847b0052011c003802b00aa084c53782770e1a096c11a85450aa206c414982a10b2628bc24e88db0c462aa418b82a705521cda554c707054e1c2246dc59d005200b446d84f3062e078c14086450c961b2c35386bb0d262aec554872c95772aec3d4869b88ce1a6a55dc59d005200b4554c559153316d4545c3e106d11a6e283856d15150c5e279859d0e8e1c743a584650ab207840d285070ada122c346868f0d961afc34386bb0d360c5c23a48db8e261c1c38484670a0e15b40d281e511b50c5e2da84cb062e1cea54ac181056d2a2e0d2848a94ff174c3a14a7b87c228de014802d146d29be11c870c945f11ac5174a6383d6082252fc49d0a3d18863538620946f0ee41b54a31826a28c2517c4a70ae61ada515c50f0a3d287e1a3840f07951ede3db8cde8cc31a9c33047b788e6335a386c02900561c32196c32d094e282c3db85130a461eec6a787cb0a0615942cf805300a200a4015805500ae09dc12d82571aa20a4c14e854504461d442ca81df1ae60aa422b864f0f3a194c36a87710816171a50dc5a303ca0a9c1404a0b84ee0ada4ffcced19d60dcc5f549f9804e00ac0f382088f6f0cb425387bb0e66141c24e802d08f61ec42328029005609dc12d825705260a8414e82350ada069438b8751091607842d182a70f6d236e24587b7935a0a023c2c4dd0a451cbe313864a8e471ad41a28a36865b0cb426b851e8d6f143c24a432d84260cb43e586238ae2177628885c8865b1dc4196840b08261e743c0857507661642196c32d090b144c28f432d8d6e00b423d87b1008e001c02a8717065a1eec2b9850f03621252196c4ef0006011c028809f0e66001c02a84850366177402b8009008e121416d856503c214242cf802700560ab40d2832d1ad207e40fd8b128bbb1594277873303c214242cf8293055a06942ee8d73053a1d42196c5650a12167c15681a516b63154196862288f711a423d46b7804e00ac150820e88f712b423d42138426236c35b87b68e1b09dc12b46b7805200b42a4866500a20d0a355c3af071d1a2e353868a8d231c6c2e9870c8ccb0ee41b344898a0612222f3c6b30bce0112317c6650089084e10987b68c0b19b4300c6b70c0917ee6d386788b371afc355853c878f1ae4300421391b61cbc554862f042614fc1dfc2770b2909761f489548427129c25a858f042602fc1a080bb075e028402485a90b4e109416f8a7f13ea2a645458abb141601a40e5803704ba084410b81b714f5097611886310d0217ec04b42138b1e129c25a849d09c6136410983bf089a0ecc5258d57007600e401e822504ba0f1c50f8a2f13f228ac10b832f0e450f1e12e859b078e098c54c43c786f20f1a2cdc26315290f1e2d485a70ed61e14208877884bb00f401c803b13fe286c5378a7b06f20cbc3b542138ab213ac23285a70b36138c26c83af077a019401d8039007a36cc1128db11b6e141c2b681a5091627fc5318a5f14361a3c34882190426)) (q (ReplayFast.packedGroup 6 0xfec2dd4e3f816e023271ec37301d1022e0fd808a9c670d2c1d783669c2f38cc70b4e3b8a9a0b041b34e398056009c1064e3789c2153c10582c704a938d603580869c67002c024808e9c330bdc70c4ac3948a04b451c4a3d958604cc51e4e3181d218141d24e2f8bea025a2f7c5ef02e90cf6192833c905711a4235882d093e20aa716c0f301d128a601b8033145138ae2a0854d08d611b416d83949c5313241e74e25868e0f2a70cc46b08da0e0416e4aa385f60b32328c1db0a3d0b1e0148e18808b011432882c68003000431647b3817e0d0a093c54106061eca091c127024635fa186c5bf158a2a8a161c4ed05860c341914e19819e385e0388d7e8f5f19f46d482828bd317a41d2467f899a13541134589821219fa1c6c58908e61eba1c5c38b071a154a6efc61b02f531a60e981b4965b126c6b584928db72cb463481fb1955196601d803902e1149e6ef8d950fde385c3f28e110a4e388c3f645278a4e1f846ef83b91c3238443f68a6f0db61b747148341067e1aa471387df0b32060c24e84a708ba0ae43f483e10526141435786590b69149e6ef86db0dba149c3f68e1d0fde385c2e887e50fd60ecc7128e2988c2060c0c28e2709661492713c6a900ca12d42cc4e258db61b741a0833f0d521a7a706c4db09a6148a293cddf1c1a38442934e238ba21faa70fc3af1b6d377e70f87ef1bbe1f8470b84190fc93886235857b1c35387e6ef87e11c3b15e42ee4e1b8696154a6efc3ff1c361fbc20d84210fca1f8c3ef8ddf0c321fb26efc34707ca287c33b8669068e188c6d587eb0fd20b446ef4e1b8a4e0ffc20b87e31b2e38443f68a6f05261f746d8ccdf07d236c2293ce170fc9149629384cd0a49386670887ed09e21f72357c4670d5d385e2e986470fd9196632c86ba9c2b04a41464e0d9aca1fba34ec6550d3929be53787e51c1a1f9c2ac8e138fda38461fd8e0f854616ea706ce0d0fda13f45378d6d0fc9383653787e50aaa1fac1dc8dff895a37fa537ca6f0fda15643f38e070fde15543f58e0b8ae2382613b84ad0b2529be70387ef1b96133427e87e70aae29bc3f54e078ba61fb427c85d31b961fb2702c1890361380e18982cc9c03151412944ff833e13fc1034dff84ee16626fec34b078136b627f8dac8c771a6c0d286970c7609aa32dc4b5008e019230fc0ef01aa034c2a945fd8cb617f216bc0c701c100d6243803505ae196c30f4dfb8b1e0c1425b8dfb090511e617f84789bf7163c27b84b680bf017c1e04df980b20f026fbc113078137d66fa8401080e22ca6fac8bd080622c223cc479059937ce06b85528cff0e1c077451b8a36120a2fcc5f90cfd37c6038808e9bdf01a404c808912ca17da6f6c115056d37ae065811f01d218243084de980e6379e05f808e9bcb075c0d04de387d20fb44014d9b805a366a6f0c40f19ad377e2b0839f08020dea6eec06d0131064e0c381929bb702140aa4dd9817a024a303c3c70c0d375e28585c69bab07bc6a58545052119c61878322874f366433883a69ba7140415285b89ba313241444dcf8a6a171a6e6c5010b71186614f86190b71157e2af8a429b970a8c2dc4dc983ce089a6e3c5db0b69371614c811d1b1d370e1d98db69b83127434d4dbf80de007233dc11d0cf536f62b983be85670a741594dbb853a36e613b82b29b6f15d41df4db389e216d26d8c4f11a9136b60cf847c892b15ec24a46378ada069434d863704cd368611c828c9b3f07bc6b84d9d84ee0ac26c9c2370505363e6a682829b13074c0db4619899a1354353428b86e6344a119c619046507ae0f5828a8c5f08e42a9433d8c5e0cf26bec1eb1ae1065e0cb82069ae30a7455d4a8b9516134c6b744a58aee14542e74499859e0dea13cc34d06c507c62b984a50b22164c1cd827906f60b3c2498499099a2d1c0c4847c813707c404d82269ad707540d84d698ae2172a0d3c1a70ca201126b3c5df0a7935962bc85ca94970c2c5254d61875e16426afc3b90b21356e113822903da06d26a9c37b0cd219da6a8c1ef051535266b585b49a5b15c42e74d2387c60c3c3444d1f8a323492198c339066134762bc8d4a99ef079414c85b51b460a12676c6610cf133ae1c083c099bf0d1c1f4830f0791298e1fb83d8949716740f282991b11287e18883c88e271794318c63104651b2e27585b48d7f079414446b98b4636b232ec5a10cb912e62ce84b88d670cfc52546b1861e352233dc5a30cf51abe2b58d9c8d4f169c6c943318a0a0cc2352c4670e2512260a284888d4700cc6a9420f89f6083a350c4fb14c51a362cf8a1e8d1316846d04475854e35c2142c5a305090b16232847481bf008406f41938046064a0d3c0250589022e00f808a810f007c0434089803e0222074c03301d1038601080e0812f00c404b40998062026201ac035034d0b1e01282c68d0b168c69142d5806e0b52169c03705a50b5e01b82d68917119c24546138d7e184a340c6bf0d111966365868c8bf31a942fc46538d4a1962304c6b30c1118ee329863a8cd71a1433546158d0a185232ac6a71b1d194632886548ccf1944333465b8ca2196a318c6810c61000635c80008a7b1ac429e469d8d5e14f2265c6a3099517b635084ca8bd71a7426540458bda01122f2c5eb008917662f28044800317640004cd78556142c2cf811d03ca34b2327c64f0ca6) (q (ReplayFast.packedGroup 6 0x9a422c83ff0b8e13042848973023a0f341f5893c88b317446d486d50542219c1d584bf1df20f8422c486790f23ba443344bf902a3ba441344598ba2116419b818108c11166325865f08b225cc49e830f010a13d419044599b521b54325865f1dd2253415ec08509ea34d2134cda90daa19242e889d1097e171c2ab82bc80f70a4c15483f71b2636a436a85d105460aa42b182a100f609a215ec5030a1225f2134c3f710ce060420b8ee708ba0eac438407b8c9218d42e882a90ac608dc4fb826904ce068c20b80e70ac60aa415183f71b521b5477d82a11cea0d341ed83d900f607a426984e509b6137c4a283ab07220e4c15e8458928b078c325862105460a4c4a287710ee624f43cc8d29031e3bba4a2c1e305460a4c15485a314be25124fbc56305520a8c2e883f71b521b5477d826d0b0a27da77dc8150a123b9c2e3881f07fe3be24fbc41705420fdc73a834d07b60f6403d81e909a6139426d84df13ee3be61d5818108b927de0f1864b0c420d342d482a305260aa42df857f0b4625143b88773127a1e6469485530a46147c0c7857d04ae12ac0728a08928b36a436a864b0c4216a42df85630afe142477387810f06251469e87991a5202147458553031e27dc2be848f03193bde04e8342897f27442e384bf0a12290c4b9834712d1364e6c981191deb105c00645c387d6047418785c30a6e0f3a2e1c11d03c6168c18784f50996170c1e64ef3823a3a0e1f58e829de313e46b74eef831a34f2262c11d09893bb627c84849dd70aa46c98e47023a21e2774c5090822171a773c5090826171a4bec97d1b0e2602770c50b1dc13b9626984db0a3d3b8e2bd82d9071d3b8628488b8892f143c24b4edf895215ec28782d909253b7608280ee9db713ec28f4ed98416390c28f83030f653b5e1408da30b69361e2878d869dab1e9c2e8879e8d3b119434e4ed3807600e40b44ed1852a391a328c1d71cce1942767c1a50c9218d41334ecd893a12120bcc05b013a356a0bbc177008205e229ec5050a793b2e75e891e9d93158c0d2869b0b0a099a763c475135a1a6a762c11916253b0e11081d51ab5361e27b8d869d830c0c1a14ebf83ce13fa75ec5d112413aee2d181e31d153ae625483429d170c2c7454eb783aa06da75ac4ef0bd93ace03c812a9d63078c32a4eaf89ba082a756c337066534c627b8d30841313ec1044eab9c92148a56bc41f15ad3aa6015802904b13a9e0f384fb1cf13a960d2848c9a7334e450f4e4d82de05ac03b809e8bc7144c72645cb88ce0c442f1441d8af210742e546b9823a1ae2743c42102523a1a747c0791d1d3a8e28a84929d4300b401584828abf119c2af4e9f810a2cca74ec4df0aa508f611d823c9d371e642a94e99826a2c2a74bc57309253a561858654949713c42868a4a893700f401f849a8bdf01ac055812f0bdd3a4e6d6892286fb15ac2338311081a0b441be85ec8c4b119c31240c3813a030a735c50f1cd53a4623385050ca9178e28285e2857b15ec15e4e8f81b204aa73ac4171ce913161e784c5148539ee0f38b5b9cf639e45ad82068c4b15ac521448b843a189424546b78af61ada100c08509ea0802746cba1182604d458d4e8b89ea1952744c31107a13a1e14884dd09ca173c2a183de9d0b2e8c60a8135163d3a0e18783ce9d0301cc04746458cbe0c8a1bac64506ea05140a48ae29cff2ea460d8135164939f626d83de9cf7082c05b82209cf3082c05b8dc89cef00ec01c816e8a7b15bc23382d11c9614f4132837d8cd60df26c1cda7091928d64f381e91469132e18784cb0caa36a433c86b083d301c4048419783d2065a0f7c1ef157508f62a8823d1b060f7a73ac35506260f62739c49f0d3539360f384fb09cd282619f8a089c97119c725465b8966196a0d3c2e5034d38de2678e36806b0bac01a465d861e197204cc06d013137ee0ed8dfa8c7715b431d4dc587da3712723c2371ce5041e01d81068bf302a42fc408b815a022a71ec0a91c8d38be07b8e3c832706f40c94e17804e385a328c4fb0ca137be0518dee9bc70f946f147db88ae3932357c5050d5d1a962b286a48d4703c435144758b4611d2315c0a7046238bc31545278a4e1f6a71fc06f1c7d38160e88e04857b0bd415e421389a2084a5adc18916b52aa60158aa89ce7078c15482808f3308f43cc4e71823a0f32737c411079939b669c85c69c9302fc049451b8606146c724406180c601840d8801901dd39ae27d85209cd302fc6f84e67899a1374103407980f601e4273479984760072319c0bb06850c7e278830f07d20c7a083c1070f3109ae11b826b0c660a02317c5ab0c5d39962a185949cc711b4235854d0a820e3c6fcc2f505b508a602e8df8844308a426e82209cc3106c21189629cbf129c2cc4e5d852e1fca72dc0710119396635689ca9caf150c2c84e5587ba056c1ec4df389ee11f206cc0d91be53916031834285db00941768d988bdf17bc04445f980da391220ac2f905b902f605e808c813302a41948429078a02642fc84149ca7076c0324e51869a0f72727c0a301310cee25684f70a3d02de03780b7011d00361a683da800b00140068064864b000c005806485cf0b9c192833a9c9b0c0406083429c97166c347848c834f00dc15d81a69c93076c25b407380e601d42734e4786520262722c3270131390e27d85229c83) (ReplayFast.packedGroup 6 0x20ba4cac4eb1b0e26ea4a8c2971c8d14be14b84f303c6193436283ed023a16d429782868c3313b42ac83e90b6917b623285a303c63ad22d8c9510b6225dc4ca81ef123a186444081e30b4613d41858d790bda26ec2338e6e932b142428289c91a72270230cc5b10a26390c438830303ce13ec3d982a1041516c634a864d03de24744698237054e16c444084fb0c322724288851f093a1a6c6d589c08c3307bc48e88d3054e193411b85b1110211d408c89e705261b4c28585690b8e0ffc30c89a5132a13ec1a98e7c8c3307bc48e864d0c3211d273ec3df09ca136c76c4995932a37a44bb4d7988ca13b418585ec8e5f07bc48e8619823a20ba10ec2a713ce0694397821c86fb07bc1be891c83df07bc299c29d1b4108fe0ec81a083e708fc0f982908a5b0fd44a841ef83de04a44d241ef92a214b44e48619138e0f0c1f481ef1afa220441781e907fa3a7a296c52d082225da296c82f023214b432389c68a5b07bc6be888109e60a6c1f685330d7616d429685290796367c2ef88d30da6375a299c6731a420f341e584c10a66171a146c5051af107be6cf88d3047235f444081ef138e13cc2ce8923105e26941f682ad139217746ca857707fe27044bb84670a0a0c441464e6f9b0e2702736c9771af70c4473741ef8c3227240f782ad11a507be14f81ee8d4f144435346bf80e200722f5c3ed105d16c60f1828105260a5c2d7c699138d14f629d85330556193c35f437d8b4636ac73689c107fe119c2108e1d134a26544bb8311068e1414153823711a614f41be89c70b5e15642d889bb143e38c433c8eb111010df628282d10ad60d1c18884670b46374c44081e31cfa17ac1be8d7b04ca123273ecdd3110213d44a84e6d9a3e0a9c4694e53805600a412b4a05958a28126d1cda3050d385673e85ce9c070a641f98ed69b9f127c3574d77852e1f62596c50f1659170e41f85c30fb1349e03d88f49a2701ec48a4a9980f623f2531c5090a16226a32ac1e50ca90a366b8828d03be04646bb4a5f85522292525c1e11a4d24be27d82a114bd24b62088cd68f6f1edc63246558b3e142418586550c961b446e7828092570a841584923853a385248dc3f514950a3614e828c92230c0c25b468d881e39b434649078772165247cc2f705b923ae16083628fef0c0c72942cb85961fda32ec4f5010a197242bc3e10b6d0b2e27c82ca8fef372c165c92d0596246c74a892d0596246c2eb862312551d2e1f68e7a88b70d3453142cb859624bc1edc5111b490b2e4758ea30e960b2c75089070772215c488834d082e0f641ed836311f21fdc54c8e0308260fd468982fb1a36346422d8373064e05640ab8b4e90af0b2c49185591d42241c2078db10e9b0a4c6cb474b8596248c2ac8ea1120e0fdc48888eb081e36c42e8829312560c8e0c08db885973a84483847105960f841fb891111d61fdc207830f09e2337c2e886791256197c23d84ad05823a4c191808510ad0b2e3a5874d0ba224ac0c083b908f612b423182cb0b320d043544ea38ba224aa750cea31d42384448d4ea3925a387449785d11d4615d44954ea39d42246c4968e1d125e10643a5874d0ba224ac0c083b30b22165423084b504f62822750cea11ba224b2750c5d31c3a24ba74ac5d3125d2e5600a80190255025e034809696072c0c0a78b949acf168469183471acd2c6624f81a5163139ee1a3840d143d172e2e586ba9cf30fdc77a467187d619c273ac40d1b61172e2d085ca9c630a8475f4de98ace3b9a6e8c4f91b95364e11b8ecf13cd34e62bb8d4a94bf0ae4291827314bd34d621085cc96b7078c44b4a3586020d0a263c6770cfa290c6d484c7050d13fe28c8da489fb144472144998aee129475183ff093112fe27e8ea0833f0a840cf84ff1cce12fc1074a1b9b461a1223fc4a308fd279e11b8a1a928b079414045bd89a616f21e8cd2b1b0a0f42438c4fb0909219e2848e8a900b13c427588048d6f03dc71843b786ca0da41db82cc87a337441e8468b89e23a522e1c50f1c8511de77484111a7101ee2ea88710ba225144188477134e047403d82a90b863b4451a88828b87175443885d1128a20c423b89a712a6047403d82a90ac608dc32682690bbe265c35b8883052a170a23bc5d510e225142e8897900f6175443889450ba220c44f38ed111062d6c27d8867031e254c1548563046e28d476289971dce1b44367868b1b4e18d423b89c31d9239ec46a4d2983ce39e223bc50f1b0e11dc28f4b5b89f6139426d83150416379c7214a3589f608dc144847503be2d6c46a49e78baa21c42e8894512f236a436a864b0baa21c42e8894512a620c403d82a90ac608dc2848ee7132e1adc4418a35052a3aec0428ec513ce134c26d8eaa8d6f254c27d88671cf6063c32486350c96369c34588d51c0a3b244e186b71b0e11de24e8477137928d64a9883111060a5475d8085146911de2ab84ed08ed297e13a8a0893ef105c1ec497d89f6219a4a2c07b1b2d219e1078e6710cd21c603d869890cf081c25fcde91c8501ee2ea807a88b3079c35e407b8546174403d897905261744151807b0542220c723864b03c6168c28489531d16119423389bd1b0e270a134cda90daa19342ef8347081e171c26083d080f7174415182a90ac608dc03d82690526391c1508eeb0fad09a62e88da90daa12fc32685df0b46)))) (q (q (ReplayFast.packedGroup 6 0x135c270846b03b6345418181bd0d523a5c36486f914d6069436e4087817e02ec4f58a0703ee01a404340fd81be150426b8a9f02b60cf207cc0df070e050473489ea81bf18b44b28a3901be27ac09a8a81015a07dc71a40df9472032431683c701fa291456180f901bd03f654080fd13fa032431683c7026e037a07ec111070e02fc013862d0c3a03f40788ab1144e0c046ac810714d6075c52b82af153a07e40c949fd855e2a720fbc46908de07dc0fd8de514ad18b674b8a6b0c5a289c1328a9e8c5b2a7c53589fd0c5928662a084d70b9118b65358a81037e135c31685410b9204142e28ab502ce281c053823094072ad454f854109ae09ba4fec215150125161b6846b08da0dc41bc8ab111f22ab2112c15d153e0894503458986ba3a6a1c2c06908d611b471e8e4f155e0cbc6fc8aac818b135c2708227153e11ac23781b914d603141328a26818b031403f803b070a28e43b780c9005228421c2ca9f0a82135c0b1833d956a09be2e785c502090896235846f0422086c0dc8a6a841702940588a00837b11a42358057155612da082c46f09ae11a42678105037a0a8411f851e837b2514235846f037208940de825f04c2286401d826f04162992137ca5d044a39f410c8d7913f906f626b84cf0a3e11ac4a2846f037239f453084e1044a35c47518105151e11a411f82a114462a32082c46b128a11bc0dc8e7d020a2984092854f1ca6095c1128265144203346bf806704a613846b882a11d46213c6c9849d14a206f453e8e6d0c5638fc50141059cfa08946c9849d14a2008c2a7825709c235c4235846f128a06e4130825f038e2864066810501de1a7c1be858704de29cc182835f06ba16241d583851a7229ac53b8a6d14f2297402d833d068629c219ec03705ca02d418c833c86fb0df44994a5194aa296c12f828f14a1251626b84e1099e088c147851e8cb7135c26785230182196a448c06d0c5501de014846f08da01dc067801c844b089444884d709c22512448c89104492aae26780469123133c7664225844a0a844484a67846e22be0f18ed6912322444278a6711ca11a446e84eb0ab20894149829d11521fbc11b81e31dae0fd44574a9b938e364a533c2a3044925165558223051f11ac23781d50369089654d88911cfa153c12989450417133c1058225051e0a6414a85b9112d0a3e147884f05363744472428f8a9e133c6a8885d0b723a1a112c54f044a1ff46a887ee844b082c6bb84cf0b722112105c46b1cfa153c1298d5504aa394c26b84e1099e11bc2368dd3041638dc1478a23044a01bc071801c9447239445482990fdd25162358d5509ae138401c82250e7122464a2889108d611bc10881b91d42299a4a2c4e11ae1224670a823708d611bc10881b91122256414989450c96369c34d8a8f13aa288c5334a8f899e372a511c46b08d2273473e81e5046e137c2a6855909d63b5c1f08d6f07b229fc0b18a2304c62a3a6b7ce7d0a8211ac4838d6e92b339f415848919cfa0ac42358eab04223a7423481a5139a155c11b84cf052625146d486c7054222446e589d5107e234c1fa89589d5711ac23782110372299a751c2a71d430b2c0d288a89d3f3a1c3ec4e9d93a606944714e9b88862ac273ece7d1b253a5e235846f18d13a56235846d05b51efe16d8aac824b1efc0d28738824304840928d7e9d27135c27082229cfb09dc0ed8e7c9d133a1c44b87d905322172743ce87126a0a6c3fe4e87852e0a544224e7d9a2a0e1a507ca0f141b05040978a0c9cdf076c68a4a31899e135c28e431b93d60c6c557471b93f21c6a507ca31141d017602e805b1a7139b653e8a5503f62792529c1c70396294a1c3c4d7099e148a16ec46b08da0e1c16e4e15893a364e26b84cf0a3d35be4e283e5136123ae1f088ea94b329642398ab29247144c4914d15860634e2627cc4f088a110c68a4c4f989e10fc6254c5589aa137428f46298a2618a24abc30112ad30de61b8c3d03f62c2a525c70305361f2a4e4c17f0185271e25984b500c9270628a8577093526ee2538e96934b13cc525492389f6315429180951d5919ae1a3868f0d2a36143358e7b08720dea11cc2391245265601d803f073104a60948e870a8a154470a4073811e024c27d807292ef0c6c1948dee923b0c4434485fb8bf60a3210ec5070439234e279829b0b690cd61888e7b19da0cd21e8c5d303dd09a6207834704d20f4414486cd1103130c2e3482f868e3a22397cb3108622cd21bec2a711c507be0f789c709f20df46b789a48acb0bd416e41ef86fa269469a81ee8a5b0d341ef41ef8aca26546c389bb0ab207bc48e89c90e5e234c15581e5105e0a6411b852c8acb25dc4e4872f11a6142c0f7891d0556079441782991382159444089e7034a192c6d4848d0c4e1b5410f832f0b8d22060f7891d0d1e34ac6b9472f8a26220427b8d87090a1cbc76148819392144c4dd8d93110221c462a84591c86075404e8eb91221364e2ac84eb03de24741548237105e0a640f1852d8a5a3b5a6bcc15d056d1cbe27b8485095e3bdc6c8428d8ad60a322f5c5a909be0c5474d45b18b523a741ef45af8aca171a295c56d1b250df61be89c7054616bc1bec52b03de247411b837d105e37141ff85cc86fb0df4295c5eb139216c42ef872f1cd912e629b852b0a6214e425c4d3988d611a425b452d8a5a) (ReplayFast.packedGroup 6 0x29419787be814b02946ee80998bea0432044c07f00ee117c035407780fe2acc55a83c50a9a137c08c83dd00ce281c059806b099e115c55785b707720ca404c89710ba225ca037c9eb00ce281c059807f156601ac2268e19155e0c6c55683271bdd019e059807f156601ac2138005142200e403b8a39020e019c513806f156a113c52280f3016e27ac18d85ee80df01bc03f8039000a284403b8a39156604f407e406f80fe2acc01c8005142201dc51c83c509be041c2a683dd016e0c6c4004067820e2abc01c8005142201dc51c80b300fe2acc0358427005203340b38d7f156a019c03789eb063604f405780890be6199c1738aad05ee0b72083c0b300d6150426b844d020d043630b8176816707dc03fc06b032601fc0358427000a2844501844b08922abc55882f10166049c1128a93021a08fc51380cd074a0db4077423f824e01ac21383a9074a160c11f8ab6844b2ac455782f100d6109c2c383a8824f01ac213866f1bbd041e55a85cf020a171454f407f800a0f1c5084071807236fa035c071000a2844235846d00fe0f0c216842f07ae28e40358a45020e05840af82e1140e289c556806d0196047c19e8610820f01c420f807e80d701c403f841f000a28440358a270203033476e406b820e2ac4080807100fe10bc1eb8a39085a0f0c20f81271d2a2ab41b9881b1bd61104033806b155e379c4f54127844a049c1718107156201c403f842f07ae28e4235846d155e110416382e1060d041e083842f956610bc522843d000a284403f854d09be0f74216802908de11b43798d3c885f01fc2a684df1ca910b603f84df0a9a10b455983dd07ca395452243e5800a0f94508442d844a0014508835d082b15041df433d8c1238bc19e43e58292033c1cbce1713d50b1e08080cb047e0e943028e2c847f11ac236836d06e610545564225858e2914112823f03dd0e1610c862a844b01fc03880051422135c267841f070a2ac40fb82250b0e2a4c127842d0a3908960028a1100fe01c420f8385156208942c38a92844b0014508807f00e2107c1c28ab108d6093c28d8224870b00a426f854d021e0f04027835d02460f72163ca1900fe0b1c0388a9f02c2281c08284d709c22a0411385d50ba2086477888d4858f2864082807f00e2135c270854f099e11ac236816102b6107c1708a0714720a4454f8aad00da0b1c155851f1502148c68a81bb0c550b1e165890905a223ea11fc43d058e2aca03fca1900fe2acc1f28397070a11a42378dd3047e10b62bf8005142211ac1ae8ab10b0e2a4c28d8386870b0e1403fc07f07c2021c1c944298baa174441843e5872e01fc234846b156e10b4559842f085220ac1f28837093e20f2214c46908d60f9c1f689c3093e26f21c9cde308520e4a217c087085b0014508835d156e0e5c2c18ab0872f135c2678397085a0ff428f800514220d745588071085e07bc21f8443155e2914181815f1c5510be0028a11099e16e4126869e885b1094038439780fe01c42a684cf156616dc1b189f1072d10a61f383eb12a50e5e0f783e507ce21021c9cde310620f8c404438587fa2aca03fc07f15662a3c1fe42c7800a16245084175810a252203fc07f02ea208c4d383f5129105d603f80c50257209c1f78800818b0fc41f9894c810f133c2db407f899e215a038c4df0a9a2ad40628ab307b201c451c83c500fe27ac09e842b104501fe05b8a07018a2ad42a6807f06c6021c194832f155e2ab418082dc810f2ad40628ab300e228e41e284df0a9a0f64267896d101e0fcc2db897280ff05c4038c4df0a9a03141ec8ab5000a28442a084d7019e01fc4f582c700e200ec4ca812b144e0e5c4a28ac50ef101fe0028a110aca01fc04380c5140e2acc55a8aaf063610a4194893a810f00145088565140e028c0628ab3156a0e4c0608a45150210b40a483850bee17d44b28617010e05d407f8a92872728d406281f78a9a0d8a062c00514220d740628ab508622ac2062cab5018a041c558842f000a28442a0854d0a9e07dc2d885650726281a2b2c03900ed10be1b6836f03ae2ab21c9cab508d611b4731896305c20cbc55641f7820e2ad40628e6303ed08962c18ab683ef2ac40eb8aad06de0ff440d8dd31c9205ec4f541d788d611b42b2417b90d602144a14107800a0d7450840c5818a2abc55a8005142210bc19e40c5800a28440bd8a45155e15042a681f71472033c1ae8ab105e2075c0ab8a2707261adc3bd810700ee03144f541f7800a28445578ab5005204641ae8ab1044a07dc33685f50c021874513803b019a186c6bf806f00ce38f4503461d81962514074461b805200ec066815d0edd08960028a1109c2133c07b8103144e2a4c127824d14ae2a7411289eb041a04ec0ff87d0844b001450880cd005200ec6bf8aaf156a135c235806f140e09cc1948d5b044a22d20bdc005142205ec1e3c101067905ee55780b3000a28440bd861b0cde07dc19ec35d156107de55782f1074a075e55a846b08da0db41b782e1155906f6235846f0369064e52284d7099e1154291410788de11b401386be81fb02dc4f540f99aaa095a002c005152603742a7825708d63554535825f153d037e234846f054208fa002c62d12ca0e1c54080fd148a03e4058808701be133c6c981db1a2a0c0c083827b0b720a7c2db8325000a04ac1eb8a02820f)) (q (ReplayFast.packedGroup 6 0x1dc43b282cd0f6213b416980090e66009c015841305fe1c5c10786a1055a0a4c32a875085ff374405287710eca0b4c00487330a16167c0f08e8b0da20ab46f442f19da21bfa169c46508ce1ec416987ba844b0aac0f286b8814b0c1c16685d10b5a029413787ad04160b84152855905e21dfc17f878e814b0b342e984f10b5a16fc029805100aa015c02384fb044a1a443a482e704ee15643a181bd07c20292186c50f13750c1e2e885d30ec61c3413b8545120e1d72169c4f705a50b9e014802b053a34ca169c02b005a11fa11fc2a1053a1c22105c02700561c540fbc2a1041d064e13b8592814b0aa414b8a66801300b400481930b7e02940fb89f904161a442e984f3053611ec3cb85590eba0fd42da86bb1a7625446cf87428417002411f820b014a00240c9859f1b3e0c1c3a884650eca3b440f1864b10ce1dc2105c9f9001208fc38b41f7844a0022052c009005a00a4052820b0de102960168009005238cc37481930ba6102437f81f705a61a6405282e70dc61bb414f86d90dee348c18786df0a06177c2f6423f805200ac11f42d380120c340fb84bf005a00a4719805300a2015402b877d0ec21e2c3cb82d3068e0f8c28984f90dea148c19b865c861b0fec51b4307805a11ec3d842d3801200b423d82d285cf129c77642d393f21c3a004c2d300120b9c0c98d9f00f61d42173c0090ba2064a152c029005a0d3415242dd869a0fdc4fb42d39c220b4a004c2d31c220b7416981930f8227e4166871505e20024173877e80131eb42ac82ff0f1e0d341fb802900120eda17fc40f1b610bc614d86fa85cf0b4c170c029005a0d2c1d5836685bb1d8c16981930ba238443b242d383263744137c26f0ba217543ce426f83de174c3e0420780a600a4016805704dd064e0c982070ed109be1b58dfd06d1081e0c982071ba21f2a103c193059a1ed4137879307d21c6c27782070f8e155c6cf8757052e02240f186bb0ce634ec3588702859b00ac01682c789ee120a137c19303ee1f2c1a68029005a09bc152c3f706d107de1a68029005a07da137c1930f46081c2eb87c6840f064c014802d040e0d3433283690f460f841fc87cb0e061da4278871b08f6021452587b50ab216d4361865f1a6e1dd2103c02d00520894015820706d20ff411fc2a3062d0896016802904171994103c5510e19075e0fe8c5a8327353c0c98d4b00a600a4016805703ad07de1fc8368832700a40168d4b1a3e150c0c9844906cd075e2a1857907820d9a0dec029005a394c2a88368832700a4016854306d105de3d783ca818f2e6474c8c04816313ac279870e815f13cc45740a98cfe3642052c2a503ce140471c40a1807a00e4110409f968e37240d8409986b2154a038c07b1081010622b838680070e1c0018e4905420ac41c38041000a0b042a684e1099e01c415782070fb6093c1b34071870e39240014043800a0b040c94041800602c4021804113f6029c51f40438026028404780028083009c237846d00e1000e02180ad018e000c054809903ae2a0c50e80ad150e0dcc00282bb014628040588a3f0a82135c2a6854f021a159451980cb02c201040528a88813315042a680990729000e02180af000602b45424003818e010c05680a301420c040fb8113140200e40bb820b1536015400181bd1d26027a105c5410a9a37dc0b0839883ef010c05680b1147d031e02180ad0162031c0fb8457147d07de05780b10a82135c524844f1582173c08285c51541031e02180a9015a02c451f80050582153422a83628153010c05680af1509019e00282c103ed010e02189ed0162277c0338e1902c2275c05489ef03ae026617a8e2a80cf27cc2a084d704de27a2021c9db0a821534167804313b2031c03383ff0732082c1bc83ff000a0aec16780b113be150426b854d0a9e010404c89d702b202962e785b1014a0412105c0b113be0014160854d021a114c1b4410d9c760012021c9db00860de4033c9f300ce02c40b089de8087010c4f780b513c5010e021806793ae029c4f140438162277c00282bb059e276c2a084d70a9a153c2b289dd019601040b089f3073216c40218455014a019a021c005058215343ed836280830104021810c832715341b4417788d611b46fc410d821a03a2093c2bb05a50436305865305a502c605880b70415041e1758d9881fb0ba42f440cf83b6366a058c0b10156278a066c43f03dd02ce03d86fc814b102c186409993da0cbc4f94089852e16d203bc07712da0fb44bc407f8a82135c2e4842480ef0fcc1f3897280df01bc49e83ed127101be1f583f512e501ae31f830c800b0014234846d15460014234846d059a0bfc51840678b9e0412002c54109ae137c2a684cf000a2844035807f156602cc0338a0700ee28e4067806f156a0f640448a4508ae0eac6b68aaf0b9e0ca470b81050636274449c83ed0ffd02262a084d700de02cc03580890b9e041403b8a3900fe2acc1f284df0a9a0f6455a8067140e0eac0eb8aad065e203c207880c811301dc51c807f15660f940338a0700de2ad40028a11019e2abc4bb839680df001450880771472033c059807f156601ac2278a4507ca385c037407780ce281c059807f156601ac2138077089e113470c8a45155e2ab409980990bf101de03f8067140e02cc559806b084e11ac2368ab500ee291409980890602) (q (ReplayFast.packedGroup 6 0xada14fc28311161f4c237888d089e21dc0c083a8850713e42db8699053e21543e98e1110fa0a0c1fc8876850711bc44682a9080a0a0a237c46f1096347443685cd08fa108443b447d88de212c23e84ff10f911f6432846f1096352c2bb888703ee2182237c5cd07fe106c211842110fa21b443b886508de11c62b781a505a219ac146446f9b56221a227c44f08222192142c1e505560a12227c29907da04740bbc2a91a9a05dc6c782850bbe14ec7144283823a218418783eb079a177c133828310fa0a4c720439586260e52226c5071d4910be13583790919076e554842f1aa907660ec81db04ad11262eb895c8883175c4cf442f894634c2216c3af075607ba1f2c253047606c21e4c3e71ce1047e065811e878f0aac6eb42cf861e0fac1e442678ba60f1c16786d3080a099c1f28ee107b90f96253830d084e1214292867f05ea18ca133c3e504ce0b3c20286d3078a237c6cf82ca87cb101436983e484cf1014369826707cb142c1ee42678da6101413383dd8ad2171a133c50907ba0b3c45c85c1078e28bc0d684c3061a129c29282f5145e068c2878573093618e4326823704ce35cc13682931cbe0ae408980c100c90f7616784050da60f1432685690b8e130c144883c87b317541ec43c78da6175416783c6851308dc08e8288859f13e416785b6850704740bbc6d30c9a0a0c29d8176859f374416743d98ba6260a167c6d30baa0b3c1e3c5d30ad23ba44c142cf878e0f8420286d30ad2171c77484c107b20d1c34486770cd215cc18684a7059e16441cd837a87b3174c253802b12d10f1e20286d3078a15a477485d313010f1628185ae82ef05dc142853511010ede0bf817d00c90cd627a86210cbe02146a0401b80360cd415f43a9882e351219ec0a50d3d0bc613b8a9484f70ab4178419b804e12b40cd8525067a0dac13d859885b706dc0dc806300360b6a1d2c393018a269a003c00715350e6600389568243001c0904397800e271a1cac0070bd50dde003892e847b001c11e436b800e28221b4c0070f310d8e0038e268247001c09140db800e036a1a7c0070edd0cf600386b2866b001c1a74331800e3562194c0071aad0076003801c80cb001c032431b8a160a92178c1a505e1069e07a81a6862f0ab452f43078ab21b2a178c28d1b0237a20d9c5190a2a06ca0dec1bd1c090b9e206833485c316744d242698ace09a2166c42714090a962b3868c811313cc04440c587ce031211fc50b0a79049e153852a81470b9409340978146025a106c34b041908d62ce868a834f00940d34035838600d2059c0b30dc1083601f803b075e15d41ca420b899a13541114207887a10ec62641f79a4633b419841bd8a263554253887106762aa2058c4ab1455029600386a880af001c3fb400980120fd41f4882480ab0d2c2ba86aa80a3086410b8c94808f2d9c5b0821516f500b601689cb07e22112016c3ef07ea20ca015c5751ac100a61bb848c804f13dc256847c8013201c1f6894a800f02941738029000e08dc3ab4007805208d475480550012001c0d88051008e11c417380270056015c6d584b7046e1c743a7823f0596127c0d28b1918ae07ec63e4029805206f416680470ab213ac0528009005a1cdc15381e51dae0a64381402d805a00a40de82cd008e1564275800901620a5c0f18ed70bae0a9c1ed8728816300a40de82cd008e15642758009004e00ac05885b50d7634ec4f381f70e0d02c60de82cd05260a6436c8ea90a8a009c01585c9099a1374106402d805206f402882cd008e156427580090e6207941538ed7052e082a014c2cd0b660f840288207037a02c41368051014a002401487c70e6236ac153852b0f7100a61f08029059a0024152872107d21c92014c1bd0ac60b34023855908ca1674014802d13ce0bc432441bd80a20b9c16680a50eae1d3c2eb83db0e8502c602882cd008e156427582e7014a0024014802b04b60a4c05887570e3a1d3c0de85b50d86369c7398dab059502c6015802904b60a8414982cd008e156427582e10162394c2a28009014a0a9c2ee8736816306f476b4051814a002402886230e6d014e34d89ad13cd0146015802904ee096c149870d0aa208d402881e5059a011c2ac84eb054e1a4c76b405180aa002400381b1059a011c2ac84eb05ce0294014802b0eae1c742b882770b26096c36f849d052628bc165869b0e761a3c1fa8dc6808f0b9c015802d008e0b1c3a34047804e00ac0fb8307059a00ac01680b109061c3c14b89e7046e0a9c32586491b4e18d402880470f590146052805500a6014402b8a131d9236ac3d440b1816213dc38740b1859a0a5c0588317060e079416684f70f5a15542eb8237054e1d8476b8797054a0fa43c44317814a236c27b87b4860f0024015802d058e1cb20dec3e1037902c6166802b005a13a424180b0859b0b9c6e880090e661d4418389e70c96369c05287cb059a1ec418b85770ae21eec73987c0862f374405285dd0f950c1e6e88751004e00ac149820f0e2e0a5437f40479ba2011a17fcb6b042e3202178c72306d108760f2821c85c300240f281e30e0d0b4e0d2828c84df168426540a59ba2029413782e70ea109be6e880a505a61e74016802904de38cc3c084090ace011c27d871700121ccc28582ab0b8e1b3469582f085a702946e882d305c21e02169cdd1014a) (ReplayFast.packedGroup 6 0xc6c42446ff8dfe1c36386829b0532214a386c883052a247a18dc2ad06351c2646b86b78ba2235212ec6b70d9209741f6807b121d1c1e582813d18011c0e474807b12a91bfe4188e5d0fa11bee2b08998805b00b44aa466f8ba617544ce45bd8b7a394214fc0e3053d1546279866e8727094c700855107251bde47786f580f6256a36cc7fb0db22102378c8dd114601ec46c443b8876313a21ec5d103dd10ee21d843d0872312233ac6751dd1097612e89a88d931b2448f45b384e616ca01ac21700690486270854f02420a42376c3e707e606ba374c8e5054e24d2371cc2b176e04d459a45b3847616ca2fcc5f9177d17ce2f98b588dc32c5c5cf814118711b7e5da8c29026a2cca36dc9bf00f6246236cc07b10891b2e76585d10d9301ec4e546bf92aa021444246b98af62cb2354c6a917362c3409a8c068d6f20cc03d87f28cd710dc33546b38d6613a6274821504322b42274c4e915a51ace2c481350d631ac410a821916a11ac65a98217181916262c48b9d042e2d0a355c8e30a0e274a354c6a9172204bc57346a9828204b457f4429885220ca18ec31d0bae1754422431d9082174c4214319800a0c7418c89ee8d43144c761851e8d270c141808520835f26cc68989b68353088428981af0352356a348c30506021492346c00505de0b9455e468b9126391c49846898a2602746e446718ba61bca337c4eb030919b628b8e8e864b0eb41d883248cd710d462546678b7222d2332cc25165e04d45d84489902e204c03d87f082e338fc72d817085af362424442078856081a078c0f105ad01160e58044836707440d94129884204a232ec1c9038a31ca32ac0c303f2088a329cacf029e2cfa2dcc5b90816101445945b9919a100c45d45358a6a16e440b8405101d16e6201840b105114d641988110822208a08fc06d023d13e6130825f179513a610b8b1486fb16e461981c718750c5e18b837c88031004274880f08262062200c8211052103440b414b87e60f9c4654133826620cc2008820826713e42008534826304cc0988c07029630c2098c131027e314a099cc43184604cc67445018ca6140460381391735140628081451721194e6188bb9025a314a31fca3d1499122670281b90476094a14fc29f1ca1014602884890c7e2bc40a78b888c7f04f409c8adc8c732d1456a813516a918d600a808e8a5b14b41fe462d834a392a30ecbbb04ca302a06dc54f0a9a036a244c48900a204cc0a48ada8c3704d409c813716550f8e30b876707c61e4230bc75f0f3e0fa43c345fd8bde17f4620412b821204aa025c04f00960f022c8c42107f9031e6f683c080a3185c063404780a2011c2c88cb48c172fe46678263193517be2f7860b165604bc6104605827e054457845ef8262052c30242838bde0a0c0a4814515bd17ce2f98b4485072c7c0a08ba284b70954141825a87270e54728412b872604ac4114591843631e21d2c3d707f9042606283a507ea0fb44a4403380661642068c10901a106ce0c481b28c2f12245c7812f15c9017e031805e8c23283c4ef8a0d13b204b44ee460b829204cc57b4609848e0262302c14715f917f6585813b180917e65768141170d014602880468bdf30f42f78b92899b133475745f78b4e03642108eb28be705040a28ad48bdf053c58045ed97ae32fc1328c7e8bd700640dc4591806e16420e6c1bb036e07322f4c2f719d5173e2e78cc317da098c64845cf8b9e2f6c12f8bc88b9f09841328c8288e72fd45ff8473178117061308265190916e60e281cb186901160e381cf18b9008e011847305de01122dbc2410aa5132e21b84ca8b67065412b45af8ab239d22cfc3050781165e0fd81848b2300c45a64107806e041a068c0d101dd162610a821916810ef62cb83bd075e03ba2bcc67f0909100620484011051152610c88908a7f10142058d2712e10e3e13982b085f3152429f830505f20e3a2b2c2930561075e0eb83148ac71364268852281470c9c2fc85fd0145092612485528aaf14f465081c518c114f60e381cb18b1073629e8557039a06fc64345578a7a31d40e18ca48a7b07040e781cb18f901c603887fa8a7702143384535880a2062295c277120d05a607781688a3b0d1c6a98e7a8a37044406080568a330d2c1d68366873300e41cc40bb817600e408a805684d30474134451587ae05a2281cb8d1806050457c449f988a2ed40968c28862b0c5424f4501826604b45dc44ff98d62cbc0fd8cb089f3206c207882289eb22fc20788c489df39941b3449f893e2172276c135025e2e5a08bc17d022d07fe32c817102d602e403241f9807a075403241d78db6075c0fc81ff1641075e0eb8b1089d3103c208880c899711142218d1689870ab429344bf8ade359a25bc473030912b6154897a893f0ab4423431585520c52246c0250046007c58744838906248415388d689070aa415688a088ff04746bd445188a228d2035cac500d511be6788d0908e631c2166c727024e1e32035c06b059a26a2227c397014a05f415b4315854e213a189c17d02fe0e5a14fc313062a0072141c23b03410616237888d030a222403d85d10baa21544458d8d10f90616237888d0506222c2e9829f10f9060e0c28183089e0e5c22b8524853f0a7c42a87110772113c6dd447d852636e2227c18503060d8c1cb833f0a490ea61a0833f014a))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc1a383ed023a1d2c2068dc51a9a1a140ff82a703c615642aa88e3112a38c44e740778d7619cc360859d068e0fb4262400180ee191c000807700a6206c31181ef106215544088129104610346d5882d0a0a119c2d08d7d0fa213cc401812b1b6205ec14981df0d4d01de0298811103600043f985a3058620b42b5862303de01dc37d8e0f10460f8411b83471cf61ca433c86771b4e157c2c086ae80ef188c0f788310aaa0b44282856b08ce168c69a8823068e08dc725859b034a1a3c0d187e480a7374416180771386014c000899712f204a46ca80c704622352063c9a7034a0a343478d85025639ea029c0770f3e0b0c00080c700a606440f0405380ee247c16189c3000234d44d3811d046e188c0f78997134e0d1c2b5805312f2080416886790cee07fc6d386690d5e16041bd40778586000416285450ae201dc149829b03c204a42998d5103d60464435887510fe21246ca83ed068e06941ff83cb0bf6218a0f0c2930a221c341c78edb033e2444721411b86e20dbc5fb4077800201dc09482c50ae207bc16185cd023635f40f0411b800201dc2e683ff058a15c40f78129058615546be828707da36c408d85df0d8a234c42f42878aaa268c4b6887509e60a1c34785db025616d2143c28d0346069446241e183c208c631481651ba9046e1f6834707960464299407780020b0c162857103de34d42ad85cd07fe01dc481890f11ee0b2c1f6874b05a208c203bc55500ee26242808963023a08dc1888d4d050e0f3425e8d4880ef155403b811b063615544d1896d0a0a068c34a8663025616d404484bb124621d208dc11b06370fb408e85b51a9a12f4342411b934625b408d88c505a214140d28d830c9501de36186bb1b4e19cc69d80770e96268c0d1811a858b177400042c39b56000213cc3470ac210341688a1f0463147433c8da70b061aba100c0530401046e4f388c480ef25b403b811d1c49014e2e58996800337440008053085207bc14e8d9c80a700043f9811b0dfe20c4063842900a607ba08dc0011062031c37988330542046c21e41759d823b6a000c0010c8e05d44e58231110a0a6c000823907fa0a7438b8532846335f400041758002191c0ba417b862235d473d4175800214cc0008d7d04620a746cf8d9d03de1adc6cf811902560ff40f48175110621d41f6827882eb142c1568b3302f62ccc152817484f321d418d886a846308e40004201932e269c417897883ff168c263402d823a20ba000cdd1018e000401682990f3e064436481ee805b3b2c3a2819103dd000606380011d9607bc0ff89211b7a0b2c48188a104f623da000c20103de1b24100823103de0cb42d185d10aaa1e9c4cc8105046e00042be89c508ce25ec0d1868f0bb6166c1a28347135216a41ca85e3005a234c4424001840207bc19682310ba215546c386db09d611942d18237133200b44aa87430d7e25ec2da86c30d821aec32f8621148634ec1618349000108c610081ef0d9208040f785d10aaa235c4f38da90d8e00b46d989548403031c10082311396031c6de82a91396265c4e18e5912f20f146c081a2846336f44e188d5024e279c136864b0b32369c6e04201818e014e6de8dff04ee0efc73285990ab612740ff848300a613ac340868f0d9a08044e2869b11ad080613c820104620f1434d84f4846323444d1840f078d0806100823084f322fc34d899284631a1c35d823080a7233c02989b8846313ac2ac8307058a0f8416082788053141c0d2864b0c9209ac6d380290c49068e14686af034612741058484840712cc22742019a4234ec6f489e7116907fe6de81fe83230a4c08dc2770e6e36e205ac5130675000610887a50f4200b44aa830b0e86221435f81e30402080c1908685038a064405a811b000208c23a1c51309f60a8469444b583460a320ffc51304ee166415b84b3096a3b0c0be815d02c205640ff473b891e154a39bc3130b311a062ac86810bb60b1447585b48e5336ac2e6882d07fe1ca440846fb88422a2a2e5c9a7081a25e20f0ce611312265c28088bf10d6264c2aa88d303c213cc2e545038972246a196c55d0df5031e281832d0d22031a399c5131c851c6e1508db88e2f00b435f81e9165518fe2ef852e8b630a4c15a4503865a282a280c98907da265a276ca4d142a05044f9412d8a0613b4583812d15c503460688e4c824715342a08122826304c4280863f0c11048e2a781230b610cb63ed832c8437086410d8c7a8cb3305c59081351749026e5a3809a865b1c5c2e6817f0e2e044c196865902b218a4292859f094e1c6c1cb46598226196429283130b3d0cb638787170e6605642928313007e1dec3d3876d0e8a0aa4209832c8e6705fc38b81130cb20e5c2924731855a0a92396c5450b251cae2a185928e530b4428e44b18962329a392cc1f175a04d459445bd87f216f2391c2a90cf51c86599813b18511c5e3ed816101521c5a38ec9a9023a248238bc70f0e2e149425383130e371e6c3bd87a70eda09ec39546b38d663a3238bc6230e1f1a446fb44cb8e2e132c38747178996314421a8c488b2f165c44b85d71129165e2ea85d3112512c63db8c650b2e2ca2257c4b1095e019238ac4d309b61482179c0ad014e2b4a174c2e905e633e2177c2ef05ca3442388c4d509ba1482387c43f0862313212ec25d03dd13d627a88d68637) (ReplayFast.packedGroup 6 0xa1e0a4814515910a166b58e6b037109be0e9809e84d3239416188a684bb02fc740423f8dda097211ac6df1d0a18e40e58549070a01a457e42319982306c09d8b24833f15ec76f849b09560eda0a7cc89194e085c5b940f7820603dc1d1831717b104f6595819f184104e673f814f027a04e4570414f95ea053c5c5422b998e2fc41318c9483d717f42f786050e0d00c601b803103d62e045ae8b7f071a2e0a112cc2502762cba105c46b0cd90806634822083ff1ac409b8588831b06345f341eb806e00c45b641e1869a0d920efcce706e62fa20cfc135175d066e2898ea6832b0a9c0f282371c05064633784411341063e1b7837917c906361318c8a828306345d48c3f02822c920c6cb03028a0524570417b832a063205dc0bb025905de0688001030205a614e82b4828f06946474059802601640b441438a2e089a068c0011c220022063ccdb165204f460f40bb8b8a1aa203bc54306cd01be4d9807b136d00b60f18a1a801300041ed8001017601bc00480771342261c49a89b7081a00b408e867d1b52365c14982a116b61a1203bc9d100ee031c48580d111f904a61688467068e287c173817b0cf202540ef8da7096a08aa068c3470eaa2a5413a827311de0dac1678d910a4a02a433c820b093a02746d381f90d5e12a416540c780ee365c54a829304ee1d0c37a828d07d611fc33e8da900f61a2a03bc98f122a2a5413b8128801302ec0048077122e243447f874b0bbe1b1433c83ed1b2e05dc1498191126501de03b8d97152a0a4c13b82750496050c14385d104d223ec2d7892480ef2a5413b80d0801301dc08e80090532365c54a827704ea092c3a18143018e251c439899b046e18640f18da2818f04741a380c7127e21a431f8e8280ef002405d899112ea1e5454a894f0e860fd413b827504e621ec4da836b0aaa364429280a90112082c04e86c303f201dc25489b080ef14142338da70d5e373c24e89af1b5a21ec75d894e8013002403b811d07da0a646cb8a95054209dc0a384110ba23534768886e828f01ec4b3407785320b12004c0bb00ee365c54a827704ea092c0a18009028d050e28984f71b0e37cc0bc86a1007212ba004c299055237a436685db0286174400441438ba20c1c4d54077952a349c13b897080df000405d806f00ee24d448a890b068e159c45388fd055a11dc1f588ee80ef01bc00080bb00ee23944d08987136e050c08e867d1b5211d203bc00113a2063c08e8077033625a4460899d06220aac11f855d0ce9066e03b89d10ace066c0a185df0da60f1c1614077823a27440cf896911820c4411f80770449067e2b3819b0286177c36982a91bd1066e45c874d19ad063e4e88001131e232c0c7807b1365063e0f5807785260c8a037c001017601bc03b818f122e243447f89330e9a06462aa8e7511e1063e068828707da159c1a385d111f60c5c23b40d18ba2244a03bc29901a201dc1f6811d031e230c4b5899f062215540c8891b128d064629b85310a7207fc1e7418f868e04741f68299031e39ec2ef852f0322066c2b08555046e07fa0cdc19f1129064614c83ed1cf6177c3628307023a10346a6847511b9063e1f68299130a15540c78307011225fc0cf8868831f0d1c08e86bb0ce63a0c49f407781a202ec03b83f5129d01de4da8555053201dc2da84f1129d01de4c889b50aaa01da068c29901a20fb408e818f082211fc2e88d4d0bbe0a14362852f060e21340cf88d8831f08c414c8567081e174466b88b681a302ec068818f0ba226320c7c2010ba22322068c5d112e101be00080bb00de034448b890d11fe0fb43a586790bbe1b140bbc18108fa1d641838929033611ec013885d0582063c19a88f081a301bc05d8a6301a22404479889d06220fb439f8569055a3ba423b86cd0a6e176c17088510772066c4828191060d034603780bb0ace06040688177068e0fb43a584770cf2177c32f86c5055a078445185b1060d078638f819b08f6211c160889909e614ea0bbc89f04f60b2c25385731abd03462b38a6311ea226c20782ad0b8e1b346c28cdf11cd01be05d829900de0344461896b13220fb428681e513ce0a9c32584b9046a251a068c0d1053205dc1f6811d081a050c6a685df0d8a14bc18389e70e72213c0cd88dc82ef0a6446689e70772192c6de8da705a626c2068c97511760d1c08e84750c9a177c779893e80df02ec14c83b90ad203440378dff03c222f41f6811d082205da0f0c299055624b44a081e1131501be14c88b112c201bc49b81e50556142c25c84f104dd03461dc829901a2080429582771bfe150c2cc849d058a0aa445688c71bd213c434086cc858b0fb439140d1853201bc06884f11bfe0b1439188b2858b0a640f282ab0cf625bc11b85591dad03462b389391bc222aa05dc0bb01a107ae2b381eb078d0b0e03d88e081a3060420b8e7907ee117c22e834101a10a3654c8982850f174448442698ba223b205dca950302105c1fb82dd08be11742728ee5017636ba118c5d112cd02c6058806484030a641558de903d71b3469589e683c3156414c83f50a05068e6718ce106e22f8a0a3c07b1319050e206802c80ef08dc2b782990d7601dc69d89e7119904a60c0807b046e0aa44c182691bd2104c4d986cd082e34ac6238ed111260a8466e814702862cd45db8101016e05ba063c299046e)) (q (ReplayFast.packedGroup 6 0x27b40a48ab881bf001401285e50c8609c453e8e6d0e2502fe1c380bf1be201fc20a80dd075e0d742a084d70a8e29fc06f81311a5a01aa06fc07f082a0ebc1ae8a7f01ba188c212407f8086037c03f84ed082a03741d784d71a5a01ac26b8d2d020a105406e83af00a6048c204840b0ed501fe06f8611082a03741d783d700fd037e20a80dd070e0c043d940dd87721052066c42708320342064c6910781028e01e81db06d2094a04ec32d013a175c2e987c8813b1f342ea87c2812f019476f81b4808b0ad4004c04500120a846ec40098012133c022815b0106135c28f807502c2022e071834e8107135c2a784cf055e095c06f851e80eb013c0268d3880b3016452080f5142d016607980ff14410116004803389ae133c28f82b71cde148a004c05900120abc2d384e309b213442d585a50a3e148c18180c102be05840be822703f20f3c20940238a26356a004c05902c2008c70e829305420164151829d055e008c1b6841f047e011403a80090102057c20f823f079e0ff411540098102057c0db8d551d6e06e416d81bb002a16cc05e8033079e00242cb834506360d8407b82e9091a0f1c04183a680eb05fc0be819f1dbe15ec287849b0162019433f81ab069101161518023053a107c11f805902be056c1b682af05420dfc1c083830c121a4411d8031010206e40228033079e0fac115835b0012028c2cb822d0d620bfc2c4822f0b9e032407d80e10bfe180c30082ed0d462faa022c3cf07d63924359403182fe05f40cf850f03f2124a011c05902c2016401182af053a0a8c150815b02be014c210817f0e1e00c41288dab010201d42928eb7012604241fe860b087e011203acdab1c920ff403a408385e62c6c041837a80eb01d4040c67f0d4101d603a84390aae0efc081858704e218f42fa80811c8a06da040c0470456170404b4075808a0f9c0a583f310f22454153831a808b155c07c8cfe806305fc049810907fa08d2011c05902c201d402c82af053a0a8c1508293019a0944078835d07c203740bf815f02e637641b082c700a60ffc0c88597004602a4018843f079e13fa018c3cf0635008e19b8ec1068615e417182f507d600cc01183a1073e0f3c022803105e6020c58d4045839219740228ca48063123401885e70c8217c41388b23193a317c04080850115008e01984470d06184c0aa8ddb0106008c04e8045045a327a04ec1a7013a11d2011c9ff17de31b46628d0301ea008a078c17f01e2109207ccb85089e32f2078c2cf1ca10336212805900ea03c40bf82af053a0a8c15083d30e1e0d946ec80a9079e0332078c059084a036638781e0813b0984190407582b60162034c60701e10026004841f047e0502018c0311b320e741778d0b05d6343202cc38505460a8404e80590842108c1fe80931c9201d202cc06901b202741508e3f05460ff40498091083e016206cc06905460e9203ac22900a501a6150806900ea027206bc22f1ac501d671f81e9012201d414e82a31ca2042406c849e813b0a8c07c859101f201a414e82a3056e090413a83a5025a0f3c2898daf0446027419883fd0d22144c2d483d307aa107c2a980d70afa124416482be81f301a4028816502c603e4210829d00a22e5407c8375054636ac15b8c6902120f3207cc375053a0a8c06ccdaf079d035e1ea84e706ce13dc23c8aa30a4901e62a2861e80d301a41508e49067501a61c28069054616441518069081a0a84151829d00d201e40968ed309ba138c02982b7048209d419d8c55062e0c0c02b83fd0c6605e41e9873b044101e626e84e309aa0f5c03c81651d1e035c5ca80d903ea0884212857b041603e20a0c1ef0d923b2c19187090ba213cc2aa871d19ed01a6034829d054203641c2805081b3108426e84e309aa01e40b285f7172a15dc0fa8201056d01a61c28068812f2bb404b8b4e80d301440b28163050e0dd415184dd09aa138c0288079053a0a0c10c8069028209cc62a83eb03da08846ad803d091e0364747801d06aa16da1c2c24d056d05162eb893280d30a0c0e58375050e0e14034826115d605142fc4229845210ea06bc54b01ae3aca23ac44f16dd008e0e780228883011c1f542878be60a1c32943c78b06161c66540cd88820f1c0668664889f0e142a4806915f511066138b31026a2eca066c587019910a637b895e828b051456c4413952229a41318a2487db0fb461043919cae34fa1b9c69106e60e42207c3cf0961103620f83fc84172e54110820b18d10fae162870903dd0f3e18b8482879b17e413286e0862f0c5c2ea85d70dd10f2e5938c1d026a2eaa1e3cba7164604d460c420b8af6082a1dfccc7183632842a48b7085870b0c2f68be104c632221d1c2fb0a310e36205840512e10dee42c884d043a223a1b9c03f02fe05f419483b705ea14921b7c03b09f10d961a182fb06cd0d260dc8d6b1dbe0cd21a2cc6f196a07ec5994235846a04e219dc4d50f090cd61a18524833f143c0cf8494865b3b540f740a3995e32c46098b65014632b2162c32d058a2382196c5d50bae23920d3cb1d17a232ec64f8cb90106069a191c8850ba2220a190c321010207ec1c28b4886432b2c2a48ae886372cc465981fb18d90b9e4da840313090b8658982cf9c1a3b0477242c58ba6238a161c5ed04c2097c5e242ab8b8213e45ee428d8cce16e4462841111ad) (q (ReplayFast.packedGroup 6 0x9a40bf801d02c2017403385a9083e011c1e9804b006215f402f80df03fe2e8409b8c1280bf083c7338072808f066c02f80471c0a0e4a033c3fd00de04746144059813637446ce815b1b42017402c891f00c724c42ea893480b3026c6ce815b1b42017402c8ebd03dd01661f9800509f6065c04d817f1ba2066c6ce815b1b42058402e805907fa018c025804680c722942ea88a880bf13ec0cb8dd1033609bc2204059800a13ec0cb809b003a36740b085a9083e0ac4137897d0062090c2be834d0181012e04f8e45050900c60bf84fb0a1e01cc1078199076e12a429082f5092d007604d8d9d02b636840b0805d1ba20072002c05d013600146e88d9d02b636840b0801d803a108404e401d807a088402c83fd008e1c9c38f80950e69001604d8dd902c2056c02e82b1003a00146e883fd0212031c6548c2116ea04f42a4824f038a319a002c01d0136017415880051bb236740b0815b083e10841a685bd0b5204446d0817f04e60edc01885250af20d9417d824f1a62103a018c0cf09520d9c2be82450181007604d82b1000a36740ad8da11ba2058400e867f090a146c054401d803a017437f8dd902c2056c02f8151003a017437f85d50bae00c41cf804b1d0e165a025c4211c3a36ac1fe804b1181017e02e816102b6017c5798af9159a2bec1e78219073e175c70e88c080bf04fc0b0815b0bae017c5988583087e2cdc28d822480bf09fc1e788a7084236ac1fe804b9b12011a018c13b02a2309c6178591079d0076033804a800b026c0898dd91b3a056c6d0815f02c201746e8817f003a0014182859f03f2108c20f822107fa0424118804704560634134829b062900761398691076d001604d817f1ba2367402e81130bd237640b0815b0146018c02f841f07060ff40848343006208d438a871106be038c0028daf00fa007416b836902f5028e02e8dd101360edc17e8d3104b60d741ac815f060205fc6ce81130bd2056c38a8e55000a028c0d082531c020da42ee83250849028e6ec835d06b20c0438a8e55021208c417e8005002a028c16184f90e4102fe14c82950e31026e02e8db9008900be01788210ac2210a04ac299023a0fb2048c07f0fde0a9c3fe4087877200ca03ac10104a900ce1fd803280e3068c0c781de8067010422585cd006601c403a842702ee01c4019804107ee36dc04881ae80eb0fdc4134071808203841fb809b0066109c0bb8087105100ce05f8033108a01041a0833f00ea0cf4048807080eb2054284841110120c3c1e1844b066e0f8440f8e7b0cf2198400b8333012a05b408c80710c5201d43f64033808200cc070c0b306d609cc15b403381c202fc02083e101ca174400b802f006503961e18337101620843fe8341067e100440b8cdf0cf2177c32f86c5063e0b0407288430aaa09e4044883f0fb2143c1bb40e586c6029407284ee81c3024402040bf8082109c05f40038006097203cc00300f1037e00182488133000c04c4073800601ca06ec0030c5d036e001838a818b000c70d40c18006154a05fc17701660dac1398a94816703ac0728275022d026e00b804081230acc045c27304ea0daa043c5d1104901fe15484c280eb142c4138731103d019e14c829b10b10176213841902ed010e5b58b5f04c62d2a020c04107ee118420c804305e20174422816900e101761f0804305e205a41ff805d0ba200bc4128033903a204c1a3803308ed0176421880b1052208440b87fd0aaa36c414b82790b85016e27984f10f9d010e2138042809724c414a88928087362c0bb404188361182019c2a90ff10096049805b004900be2ae85671039009605b80910126088400a809a802f060c1d44005802e001200dc42b0cd500462b7842e800f101c23840058022006a001c00300fe001c02e804100ce15342a0804b132a00cc26f84e10a9e108c0438e5502b60414148823f0165000e03f800700ba0104033804300960db403a803f0d1a00ec001803d005e001401282c108d211ac5168a7715722b1c0e182bb090e1eac16a8a590cae093c2ec80f5152d0176020803300ba01fc26f854d010e3954095405d9b2601fc02080670066044c2a0805d060a07e404381210bba3a4c03f8007079e2a92020c067008200ca033c06700ff2a3c03f80070116150426b85c90139023e37e85d70de5022e547808b00fe048c1fe405d800e0172045c959011e00cc26b84cf02b6148c15081611c92022a047c10d006601fc26b84cf0d26023c290815b0f660312047c0070a9e076469c4033800e00ca03fc007070e115401940598c2e0f8c6da83ef0eb5001e20a807f000e115c05f40078182001c20a8049001601641dc808f0de61b9c372833906322afa057c297015d030603f841508a602fe00380590a82135c3798dd10b9202fc38040078182001c15840c180fe0e1c06080db0602029206dc07f02220e1c06080570e1502fe2e98104800f02fc1c3807f0226030400340c58a82151c0b0815f01b502fe2a08595055e01fa041c735043a1ef203fc2b7082a163c6c940599b3a105402c811301ba150426f854d075e01fc6e882af00a6164c147835d1caa031432d8a9706de2a9203fc08300b336e420a807f021e0ebc07180ef00fe105405f824d00b211ac23683af11f228a4001800506ba038417282510afe037c1be855714a605244f240e1948e) (ReplayFast.packedGroup 6 0x69428381730aa20fcc22380c503ca08dc15380111c0615644cd40c5921a0b4c47f40c1939a0b2c4ea84eb0ab2065205cc27700ae0ada059cd2b0bb6279c49a892902ee0fcc18340ad992e32dc10b8b7c8157027c67e843119f5027e21f84351a01018e2df8062810f10140434099876202ca02cc41b00b101e62a5807880c717543654051863a028a01dc3d9013d00de03185d30289003605b800c803f245c20188fe801b02640f5800d180a01441268c1b04a230240e3824715fa02ac00f8c2901fe28ec1308bbd02ce040406d803b18620db46168c2f006e10cc07e4099801a01440ae816118522ef40c0853304c2099460d8099181e129468f8d8881332bf460d82af04ee093c60a8c21041e16ec0fe85970dfd00ee05f8100801b00340288b33025e31140ae8bf1019604ec66d8251048e09346638263192a01440ae8bf101ea0584682809901d231bc0e38b33196a0d1401d4099954e0db41b8837919fe33d404c82f709220b7a01dc0ad0c621832006c051001a0e140f5400d82c200340b0815d018a1714299818100a202e4067843101820abc139803b0d222ce409d8ce48183042c0608b2517ba08c46508251054231840fd8cd106be03346668cd5090212da067c0531c3a1c72066c0cd0b81030608580c105620944150853d04c22f4c5e080ad03f6033c0818bfb06be036406682aa81b312042398184819f098427c823304e2161c2c28bfb17fe033618281f8818b2cf45fe813b19d20abc1308cd280a3014406280cf055e04e436f826102ba0332067c13d0c3604ec57240cd970e04d457640c5971e2bf40a6813d00a20abc0ae81390dbe09845de40c195da2ccc1308b24817f0e2406240b185323b2a051c0011c3e02c402c8833087a028a058c001016207bc2168db68163173441985d10145002e1d5800a814737444184041808202c440d80a3103901060208623104102c602083db104101066e8881f0ba220742e9881b00be0ee400b8040814b0ee402040a38bae374440f40a183ce082204fc9850bae261a03ec07d1ba2229a03ec09f00fa0284066801c81433844453809f0b9a1744454409f914a188c454809f114237442e988a6813f109c04f80d10039027e6e188a4813b0cec04b8c54812b143c25581ad092901ce04a86408017002c03940478016011a045c00b011500ce0058032812f002c28d408f8016025a046c00b076d020e005820280cb002c05840178016005a02fc00b0305015e0058312809f002c02b404d80160e5a024c00b06ed00fe005823c807b002c6cd403b8016357201cc00b00c9003e052800b8072003c00585ad013a023c01d820d02ed00ee024800f001600fc027804d053a028401d803c809b002c00785ad1b3a027201ec00f001616b404e403b861a0d0c2e980ce8073109c047805d00be05da007c62307b617341ff89c10016023c02280090846056c0268059001e34d41f9803901b20b2c39f873d123a1d0201cc08f007a00ec14c8237018209b4166811d0c3a3712005c0830c8e020c6be8083013e002c007cd95011e14cc20d815b0089002e38c808f0092002c0468039010618a439a803f001e1f342858533047204643c882ad0146037c35c878302ee0f9c15240a3811e00f458a80850ecd027e01c80830c521cd401f830d0c461f3406f82ad007a14cc11c82770566056c3c88181192e028c5624083811e00fc05080dd0afe374418686d70eaa1cd43de81e5013e1c6405f862301be15b452780830f9a3b44070826b045e08b432580f504e2369c320844d020e1a9204fc09f01bb374405087350eaa038c3b982a701ba1f32071c75500f61f0a070c755024e1ef206fc735034a1ef206ec0a10e6a00fc01e89c11c3a1ef43c182d1028d036616581a50e3d033e01f803d00721d6439c81250eee0a9c5af8c8f064e3242047c08f1ba21c02047c08f0e0a19c40c080cf1ced017e1d5805e819f0ffc06c8419082e1bac37386ef011e1c1401f80dd019e1be206ec08f0e0a09ec36e85130dca14242ce84f107d204a206cc6f3011e174c38240cf861a174437e408f8a22188c6d2808e809b14444e08039009a356a063c56d0899030616b82c281470d2c2ba80dc813f09dc495409b860607e204ac1cf020d021e154856904ce177c1e484c90982193c144407f8ada01fa020c04108c501fe28381a5091501f62eb88a080e700cc22e406980d21a8a033c55507ea234a02fc03b0d6901662118000809738740004027833a009a023c353072a2c4a018c0090009007601887ef003a381c3f24031806234d43f1403180621fac00e87e51c3a1f841cf856f0a4e08dc53783470fba359c691846508ce19dc3f387e90cd2128c24c40319c3a1f842938237003a1f945378d6908421f8c70587e708ca12fc3ee401d9c2600c43f086dd1c3a007471187ee803b060420c801c806300c41ed87ee8063159c29385a314de01fc11b807b0fd600c41ff84170fc61f7c1a38ee90d9e19a4521862508ca1fa40f887e680631b740c0852700f61fac0438d42803b0ecc043845c800b026c00284fb1b3a056c6d0816100ba37440bf8197006200740cd804b079e053c1f540318a2205d427e401d8136001427d81971ba200746ce815b1b42017401883e1047e107c14f80d88063026c002819b09f6065c02c8dd10532293c6ce815b1b42)))) (q (q (ReplayFast.packedGroup 6 0xe3c01a404381461a6418e403b80ae166200fc2a3003d00d600983730119007e157869f0302007c0518e1d0639007e70e8293030205fc14e82a30542387c00f803b0045007e00f82a102fe004c0c08e1f001205c415182af1c3a05f401a8bdf17e62bbc5ea859703f6097c5e18043179900d600f81811c3e00241578035196e09846514035803e0a840bf80130302387c004817105460a741578e1d02fa012c6648b270b2e00d40fd815918c609441e5404b84c22cd42cb81fb04c631c464b804383120744047401f9c3e0a8c14e8e1d003e00ec021804787e20fcc2144043803e00ec0ac8119054205fc00981811c3e00240b882a3053a0abc70e829306da05f40b98431086a00dc2cb81e30d0a193430a8153006a00fc1628047008601a45e78217178d011e70283450636114427f403f844200fc2bc4035806a0f3a01dc1590302387c15082a3053a38740be817f005a03342418035809e0882016c1ef0d920fd4381401f8302007c0bf82931c3a0a7415182a11c3e008e0f786c90aaa3b2c03182e1110a1c7411f802d11a5007e0c08e1f02fe0a8c14e8e1d05c2024c01d85d7080606ba009c18102ae057401a801f0442004c0118e1d0a660a8c70f83ce80470ac40ab85330026057400f8221006a060413b8e1d003337441e7401382fa004c03c810104b20abc12b401382ba007c110803502ae057c0be817f020203bc0098023016e0074299807d0096006432c8c17040a09fc6554019803a03bc009810100320abc10283cb014a152412f8c108033007407780d3003204040238d2f04e6014c06b80d880a7323461181bf0a91012e5ab832b04fe08145bb402382ae05f407780d50302057c0bf85cd0189007e0be801f055e0a84025810101de01e400c825703a2008c6aa404b803e0a8c0ab853302fa057c025803502ba06040bf8e1f009f0f3c0d4808f012a0202025cd1f094a3594036403f813602a2011cd870341007e0af8023007e007c011803502ae057c0bf804b0362074c158404b9c0a18d40f9820f03ad007e011815f02fa05fc01f801f1ad63adc0fc818b00c20be4710403f894a0b5a00fc023006a055c0af818102fa05fc00f803f008e03b402a403f8662362403082d9076a0e4200fc01f00960cc200fce0507ca14cc03b8483007e14fc2dc82a7003d008e0be817f00460cc4158402380460ac2023c07900e9008e0ae8022806b033c0ae815f02fe02e401a804b004709cc02380228097362403083ad06963b8a023c09d1dbe050c030403582ba088403780cf04ee055c299806b02be06040be817f006a012c02981ef008e0304027814f00f602c4364407b9b9a3762027c07d00f6235a01ac0b904ee14cc06e8e1d075a0db4110809f01b6093c055804f05f60bd42408035015a11bc3784035886231b46798d03192632cc5bc8187065e00d206dc3a301b6336206ec27304ee040403c80ef04b2006400980d701ba337439284351bce336206ec22101b202b435984351bce036e61281371761036603e82990b9a09a206bcd471b9a0682067c06b0561030611080cf01ae030414640d798560d4466e40cf994e304c09d8b1a81830304358821709d204ec5b940c1981a322409d8b14812707bc1c682e680ab15d402a83bd03aa0ca2037c15f0b9a057c0ae806b012600740bf817d02ae060406080ad00de033c70f80ef06ae0312067c0a315160c72037c06b012600740ae817f02fa057c0c0806f01830ac40e98331036e3b7c030409385620604051815d02be347c33f8dcb04ee0c72037c06f0126085c29a8b7c812714d465b406f8a6a325a036c5eb01dd01ae035817f0302057c0ab834d018101ae0af85cd030201bc00082a3055e05740ab815f00d604cc5be8c2b196e332403681cb063a0044315406b80de0a840bf8093055e05740ab815f030205f4035406f85420a8c0ab8533055e060470e869f00de028c11f80cd83de1b242aa8ecb0ba208dc057888480df0abc34f8e1d05420a8c0ab8533052605740af80e7019a2df46158cb7199201b40e58597006e0c74315823703c6047410b806f04d613cc2948e02819b387415182af0d3e00ec2058403136e175c4da406b800201e40358d251a3e040437182571bea06cc359406b820201ac37140c580d6030616783de817b0ac415a80bb813a2aea05cc27504e600e205bc21b16c608545b4407783a607441294047808e2c4c184841f15ae0fe401f841d0b5201dc0bf82e080ef07bc05185330d92155438184f107c205ac0b680bf016e0ad4149824d054216d403b80bb0d860b0435f8644809b013429240b3899a3b6c04b8e42814b072c0e08c7a801f017c0198341067e003a010c01707c2383c01040338066118a014cd9f004f004400e402180be029200ac5d30145004613b82b104ee02e453d8277056e084413b829d017214942cc8e1f0002164c2b9855b0d220e6c19b872b0e5a3b9415082930c4637442bf808d004e004401081dd04ae06e41af835d002a395405e812b0ba629d41a28c6f19de12dc68340218a1608440e682931c0a0944156802113ce36a42e986d50d5a0f72010c2ad0596069464c8c7719022e742e9802101f6249c3a9885b04e2128406b40118422004404880410ffa211441c883f0b4607944f382370ab200a2008c00101661a0c34780c10022268416989868023) (ReplayFast.packedGroup 5 0x142402c85d100b61f5440380630c962542031c30b001e1f540f185a31d163a44232883b1b0e20d202cc02100f900d6292801500be162c0194021804200d42e68d351b5601642eb8813104a20ec0fb8806806b00d46d5806907b6028c69a806f03ee018a010c571002b14ac00780150042188c01582a9014610240c9849d094e01a41e286d11b4e1abc01a404b8d12020a00ac0150043387c02040158c4614ac00780151c1220e42ac86230146064c010804b0fb202241f7880a8097015c38d40218c46129c41f849d0d86369c3578816802b14ac00a400f812a026c04a809301460294010858d001d00860528021012a15cc165809301461b0c6d383b9013d008604a8093014600843f880a5014201042b982cb04f6007404e806b016a0ae402587f4814b024c0518095014a0ee400740a5812a024c48380a28143024c0518dc30129027e3f880950b2a16642ba849d0d5e010204ec0950126017c05140958ff2024c051806b0ba20f6c3fe4093812a1fe4049809b8c461ff204ac5d700d5024e2e9806a8007144c27d873300060282047c08f17f6046c5fe408f811e346c1bc8d0e811f046c145408d809a032201cc305022a00e2028cdd100a1021e6e8831c8103374474f40379ba200da03fcdd10a5901f66e886d880f7374421440799ba2064203bcdd10b2d01d66e886c880e73744765406f9ba2209a036cdd10fad01ae6e887fa80d3374441e40639ba22022030cdd1110501566e883fc808f14540b7402d9ba2011c0164053853a02f2027c1590019012e14983068023205c41f82d11041001e2eb85d3084e084413e85ad00221f141e7804b13a61aac421856d034a175c0f2829913ce049c10e826b0c96072c07a80070c4e369c027404b8022175c2e9895d0096361c4e7404b8022175c2d6842709e208dc108827d079e174c0f285590095013e10f80c704e2029c0394007854e08dc2eb81e50a0e18ec31b8ec700fe069434d80f5039609c4065868f0d2e18f469585e10bea180430789e7043e03a414c80a71bba001c08f404b9c06210a021c813102e174401acdd1102900ae6e8884480171064005402387fe3be4200401f81a2001600f8005083e012a002c00500ae00aa002c005003e06040be817f00460b5c01f82b102c2013a011cedf03f20cd2002c01f1c3a014c011818100860ac432880050069014e05d82b08047387400f81810046014c2ea85d30d320c7401b80871365014e0f7869900c5008e00f802302b6012a027c2730069008e0c0801f1c3a010c0bf8dd11d12008c02786bd013a0ac2027cdd11c3a007c0c082c5079e013c0a7816119b9013e00f83ff0097)) (q (ReplayFast.packedGroup 4 0x1ec00d84488007005c001805100a6008a001c0290005008601080770036018200acb3b08862c32001c0030aea005200fc05d0061007600f801c804f109c0bb40238302002c001402180ee221200ec0050005006e2e883d0802f38740298002800f006c0034011800a003e089818102fe28d40464007840e314c2228d188007010401080330056001c421855506da00bc0078817004600740018829068e0c4440b850d03ca00ac2d182370022361c41c88050d39004640b850d107e004431640038006005c0c0841708b6136c0244023802e008c0014007804e028c01080330056005c007800709f600740258484804f017c0134033802e0084001818100460074013807d0912174413d883b0a1e0122013c71b002d000e00b80210146021c1098027000606f422c40238302144c02440178042005c01580351086155404380a3001e1f640408023030200840488a95004a09cc04580330a4a272401c4023830208dc01584f303c6168c14080af0c9619341f085df102e008c20b82dd08be1174269830906020d041dd8e9100ca20fa011c02b1052008c66f880a806b0bc413b82b702fa05fc02b804d146a166200bc021001e005c05185d30812021c03680150ae601a415483c50d9a34ac13b85651c8d005e02180170069010e010800f0086) (q (ReplayFast.packedGroup 3 0x404c8555046e0adc15a802d04e60a841268021015e120c28980250186195401e85188013006c19b8009056a0a84010800d03de01d403987030aaa0fd403382370d8602bc32f82bd0959003600d8009056e09d413982b50542392401082410496011400b83f1010a003400a89f50d220f0405f839902dd003621b8431186e278458480550d220f0405f8399008d00260118009003605fc00982a102e20084002800f02fa007400b83f1010a1cbc00c803f02b200347608ee500fd008e00d8005001e007403c803702fe004c00f801707e20ac405c809705ea3b94038808f052a01fc0108e690165006e00f85cc802f) (ReplayFast.packedGroup 2 0x6014c0038181000a003c00082770075001e00382b704ee0002003c00b004d0006000801b0012383400f801707e2001c00880ab003202a40ac807f009d001e2b18525056e132c00382b504ea1a441ad83c1049609047108dfa8003006c0048525067607bc03a8073003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19653 : (runProg 6 (evenMask 217) (s19653,get4 s19653 0) p19653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h27 h64 h78 h79 h88 h90 h91 h95 h96 h102 h103 h106 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19653 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4841 u78 78) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R Z6054 u88 88),Z1100,Z1100⟩,⟨Z2402,Z7297,Z2402,Z2402⟩,Z3413⟩,⟨⟨Z236,Z5175,Z236,Z236⟩,⟨Z1469,(R Z6462 u88 88),Z1469,Z1469⟩,⟨(R Z2610 u122 122),(R Z7579 u95 95),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩,⟨⟨(R u4 Z564 4),Z5551,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1862 68),(R Z6781 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z7788 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5745 u103 103),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2220,Z7017,Z2220,Z2220⟩,Z3066,Z4614⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4875 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6190,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u79 Z2443 79),Z7358,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3531⟩,⟨⟨Z334,Z5228,Z334,Z334⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z6578 u95 95),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2669,(R Z7639 u88 88),Z2669,Z2669⟩,Z3808⟩,⟨⟨(R u79 Z637 79),Z5571,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1948,(R Z6826 u88 88),Z1948,Z1948⟩,(R u120 (R Z2908 u88 88) 120),(R Z4206 u102 102)⟩,⟨⟨Z913,Z5816,Z913,Z913⟩,⟨Z2249,(R (R Z7109 u88 88) u95 95),Z2249,Z2249⟩,(R u57 (R u53 Z3122 53) 57),Z4669⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4901 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u90 Z1315 90),Z6306,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2472,Z7449,Z2472,Z2472⟩,Z3585⟩,⟨⟨(R u68 Z378 68),Z5283,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1712,Z6662,Z1712,Z1712⟩,⟨(R u53 Z2728 53),Z7693,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3876⟩,⟨⟨Z663,(R Z5672 u102 102),Z663,Z663⟩,⟨(R u120 Z2076 120),Z6888,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2936 121),Z4392⟩,⟨⟨(R u4 Z978 4),Z5844,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2293,Z7211,Z2293,Z2293⟩,(R u64 Z3216 64),Z4722⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5132 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u27 Z1347 27),Z6406,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2505 u128 128),Z7518,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3684⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z5310,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1817 u103 103),Z6737,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2748 117),Z7749,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u79 Z740 79),(R Z5717 u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u106 Z2180 106),Z6967,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3002 57),(R Z4490 u102 102)⟩,⟨⟨(R u53 Z1027 53),Z5972,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2348,(R Z7248 u95 95),Z2348,Z2348⟩,Z3339,(R Z4775 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4847 u78 78) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1125 u88 88),Z6084,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2407,Z7316,Z2407,Z2407⟩,Z3425⟩,⟨⟨Z250,Z5180,Z250,Z250⟩,⟨Z1473,(R Z6482 u88 88),Z1473,Z1473⟩,⟨Z2634,(R Z7588 u95 95),Z2634,Z2634⟩,Z3776⟩,⟨⟨(R u68 Z581 68),Z5556,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R Z7794 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4134⟩,⟨⟨(R u65 Z840 65),Z5789,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2225,Z7053,Z2225,Z2225⟩,Z3072,Z4626⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4882 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6206,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2456,(R Z7366 u95 95),Z2456,Z2456⟩,Z3543⟩,⟨⟨(R u4 Z341 4),Z5234,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1566 27),(R Z6592 u95 95),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 Z2698 120),(R Z7648 u88 88),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3833⟩,⟨⟨(R u79 Z641 79),Z5576,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1986,(R Z6839 u95 95),Z1986,Z1986⟩,(R u57 Z2914 57),Z4226⟩,⟨⟨Z944,Z5822,Z944,Z944⟩,⟨(R Z2268 u42 42),Z7124,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3148 117) 121),Z4674⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5066,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u90 Z1322 90),Z6326,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2481,Z7474,Z2481,Z2481⟩,Z3593⟩,⟨⟨(R u1 Z392 1),Z5289,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u106 Z1740 106),Z6713,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2735 53),(R Z7702 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3880⟩,⟨⟨Z667,(R Z5680 u102 102),Z667,Z667⟩,⟨(R u57 Z2099 57),Z6903,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2940 121),Z4400⟩,⟨⟨(R u4 Z986 4),Z5851,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2316,Z7221,Z2316,Z2316⟩,(R (R Z3259 u95 95) u128 128),Z4728⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5147 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u27 Z1364 27),(R Z6416 u95 95),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7528,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3719⟩,⟨⟨(R Z515 u15 15),(R Z5525 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1827 4),Z6748,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z7763,Z2753,Z2753⟩,(R Z4014 u78 78)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5723 u103 103),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6979 u88 88),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4510 u102 102)⟩,⟨⟨(R u117 Z1056 117),(R Z5994 u95 95),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2356,Z7254,Z2356,Z2356⟩,Z3355,(R Z4779 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4852 u78 78) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z6138,Z1129,Z1129⟩,⟨Z2415,Z7329,Z2415,Z2415⟩,Z3445⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z5186,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1499 u95 95),(R Z6500 u95 95),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2659,(R Z7599 u95 95),Z2659,Z2659⟩,Z3787⟩,⟨⟨(R u68 Z589 68),Z5561,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u53 Z1885 53),Z6803,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7825,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z4168⟩,⟨⟨Z871,Z5795,Z871,Z871⟩,⟨Z2237,Z7065,Z2237,Z2237⟩,(R (R Z3099 u122 122) u128 128),Z4644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4887 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6234,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u64 Z2460 64),Z7392,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3550⟩,⟨⟨(R u4 Z351 4),(R Z5259 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z6610,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u120 Z2705 120),(R (R Z7654 u88 88) u95 95),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3840⟩,⟨⟨Z655,Z5584,Z655,Z655⟩,⟨Z1998,(R Z6851 u95 95),Z1998,Z1998⟩,(R u57 Z2920 57),Z4242⟩,⟨⟨(R Z964 u91 91),Z5831,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z2272 106),(R Z7139 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u64 Z3170 64),Z4686⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5106,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u90 Z1331 90),Z6350,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2491,Z7480,Z2491,Z2491⟩,Z3613⟩,⟨⟨(R u65 Z424 65),Z5293,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1782,Z6718,Z1782,Z1782⟩,⟨(R u117 Z2739 117),Z7723,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3884⟩,⟨⟨Z672,(R Z5690 u102 102),Z672,Z672⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6919,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2944 121),Z4414⟩,⟨⟨(R u68 Z999 68),Z5862,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2321,(R Z7233 u88 88),Z2321,Z2321⟩,(R u64 Z3265 64),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5163,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6426,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2560,(R Z7536 u95 95),Z2560,Z2560⟩,Z3729⟩,⟨⟨(R u4 Z548 4),(R Z5531 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1836 4),Z6764,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),(R Z7773 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4022 u78 78)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5729 u103 103),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2196,Z6988,Z2196,Z2196⟩,(R u121 Z3026 121),(R Z4546 u103 103)⟩,⟨⟨(R u117 Z1065 117),Z6016,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2363,(R Z7261 u95 95),Z2363,Z2363⟩,Z3375,(R (R Z4815 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4868 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z6182,Z1137,Z1137⟩,⟨(R u79 Z2434 79),(R Z7344 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3470⟩,⟨⟨(R Z303 u15 15),(R Z5223 u102 102),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1510,Z6524,Z1510,Z1510⟩,⟨Z2663,(R Z7603 u95 95),Z2663,Z2663⟩,Z3801⟩,⟨⟨Z599,Z5566,Z599,Z599⟩,⟨Z1935,Z6816,Z1935,Z1935⟩,⟨(R u117 Z2847 117),Z7837,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4184⟩,⟨⟨(R u90 Z901 90),Z5801,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2241,Z7078,Z2241,Z2241⟩,(R (R Z3104 u122 122) u128 128),Z4652⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4893 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6262,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u64 Z2466 64),Z7419,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3578⟩,⟨⟨(R u68 Z365 68),(R Z5266 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6638,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u53 Z2722 53),(R Z7662 u88 88),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3868⟩,⟨⟨Z659,(R (R Z5655 u102 102) u103 103),Z659,Z659⟩,⟨Z2032,Z6874,Z2032,Z2032⟩,(R u57 Z2927 57),Z4252⟩,⟨⟨(R Z969 u91 91),Z5838,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z2280 106),Z7167,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R (R Z3206 u122 122) u128 128),Z4698⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5112,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R u90 Z1339 90) u122 122),Z6386,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2501 u128 128),(R Z7508 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3647⟩,⟨⟨(R u65 Z431 65),Z5300,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1799,Z6731,Z1799,Z1799⟩,⟨(R u117 Z2743 117),(R Z7735 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u79 Z733 79),(R Z5701 u102 102),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u106 Z2166 106),Z6942,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z2951 57),Z4420⟩,⟨⟨(R u68 Z1012 68),Z5958,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2342,(R Z7239 u95 95),Z2342,Z2342⟩,Z3319,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5170,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1438 96),Z6438,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2598,(R Z7574 u88 88),Z2598,Z2598⟩,Z3738⟩,⟨⟨(R u4 Z557 4),(R Z5537 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1854 68),(R Z6770 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7780 u95 95),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R Z4032 u78 78)⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5736 u103 103),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z2207,(R Z7004 u95 95),Z2207,Z2207⟩,(R u121 Z3037 121),Z4592⟩,⟨⟨Z1087,Z6036,Z1087,Z1087⟩,⟨(R u106 Z2380 106),Z7279,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3386,(R Z4823 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4842 u78 78) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z6058,Z1101,Z1101⟩,⟨Z2403,(R Z7298 u95 95),Z2403,Z2403⟩,Z3417⟩,⟨⟨Z242,Z5176,Z242,Z242⟩,⟨Z1470,(R Z6466 u88 88),Z1470,Z1470⟩,⟨(R Z2611 u122 122),Z7582,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3759⟩,⟨⟨(R u4 Z566 4),Z5552,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1863 68),Z6782,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),(R Z7789 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u96 Z803 96),(R Z5750 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2221,Z7020,Z2221,Z2221⟩,(R u64 Z3069 64),Z4616⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4876 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6198 u95 95),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u79 Z2446 79),Z7359,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3538⟩,⟨⟨(R u4 Z335 4),Z5229,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z6584 u95 95),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u120 Z2693 120),(R Z7640 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3809⟩,⟨⟨(R u79 Z638 79),Z5572,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1949,(R Z6830 u95 95),Z1949,Z1949⟩,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z4212 u103 103)⟩,⟨⟨Z917,Z5818,Z917,Z917⟩,⟨Z2261,(R Z7114 u88 88),Z2261,Z2261⟩,(R u57 (R u53 Z3123 53) 57),Z4670⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4902 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u90 Z1316 90),(R Z6316 u95 95),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u64 Z2473 64),Z7450,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3586⟩,⟨⟨(R Z384 u88 88),Z5284,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1718,Z6690,Z1718,Z1718⟩,⟨(R u53 Z2729 53),(R Z7699 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3877⟩,⟨⟨Z664,(R Z5673 u102 102),Z664,Z664⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6892 u95 95),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u121 Z2937 121),Z4394⟩,⟨⟨(R u4 Z980 4),Z5845,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2295,Z7212,Z2295,Z2295⟩,(R u64 Z3219 64),Z4724⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5141 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u27 Z1349 27),Z6408,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2506 u128 128),Z7519,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3686⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z5311,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1818,(R Z6739 u95 95),Z1818,Z1818⟩,⟨(R u117 Z2750 117),Z7751,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R u79 Z744 79),(R Z5718 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6968,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4502 u102 102)⟩,⟨⟨(R u53 Z1032 53),(R Z5982 u88 88),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2350,Z7250,Z2350,Z2350⟩,Z3341,(R Z4776 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4848 u78 78) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1126 u88 88),Z6092,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2409,Z7322,Z2409,Z2409⟩,Z3427⟩,⟨⟨Z251,Z5181,Z251,Z251⟩,⟨(R Z1495 u95 95),(R Z6484 u88 88),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2635,Z7593,Z2635,Z2635⟩,Z3780⟩,⟨⟨(R u68 Z583 68),Z5557,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u53 Z1874 53),Z6789,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),Z7798,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4154⟩,⟨⟨(R u65 Z851 65),Z5790,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2230,Z7057,Z2230,Z2230⟩,Z3086,Z4628⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4883 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1181 u95 95),Z6208,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u64 Z2457 64),(R Z7367 u95 95),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3545⟩,⟨⟨(R u4 Z345 4),(R (R Z5247 u102 102) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1568,(R Z6594 u95 95),Z1568,Z1568⟩,⟨(R u120 Z2699 120),(R Z7649 u88 88),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3835⟩,⟨⟨(R Z650 u78 78),Z5578,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1988,Z6844,Z1988,Z1988⟩,(R u57 Z2916 57),Z4228⟩,⟨⟨Z947,Z5825,Z947,Z947⟩,⟨(R u106 Z2269 106),Z7125,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u117 Z3149 117) 121),Z4676⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5067,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u90 Z1325 90),Z6336,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2482,Z7475,Z2482,Z2482⟩,Z3594⟩,⟨⟨(R u1 Z398 1),Z5290,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u106 Z1752 106),Z6714,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2736 53),(R Z7703 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩,⟨⟨Z668,(R Z5684 u102 102),Z668,Z668⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6908 u95 95),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2941 121),Z4402⟩,⟨⟨(R u4 Z987 4),Z5852,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2318,Z7223,Z2318,Z2318⟩,(R (R Z3260 u95 95) u128 128),Z4730⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5158,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u27 Z1367 27),Z6418,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7533 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3722⟩,⟨⟨(R u79 Z526 79),(R Z5527 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u4 Z1828 4),Z6749,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z7769 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5724 u103 103),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6983 u95 95),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u57 Z3013 57),(R Z4520 u103 103)⟩,⟨⟨(R u117 Z1058 117),Z5998,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2357,(R Z7257 u95 95),Z2357,Z2357⟩,Z3357,(R Z4781 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4856 u78 78) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,Z6156,Z1132,Z1132⟩,⟨Z2418,(R (R Z7334 u88 88) u95 95),Z2418,Z2418⟩,Z3452⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z5190,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1500,Z6502,Z1500,Z1500⟩,⟨Z2660,(R Z7600 u95 95),Z2660,Z2660⟩,Z3789⟩,⟨⟨(R u68 Z590 68),Z5563,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1914 117),Z6808,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7827,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z4170⟩,⟨⟨(R Z885 u26 26),Z5797,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2238,(R Z7070 u88 88),Z2238,Z2238⟩,(R (R Z3100 u122 122) u128 128),Z4646⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4888 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6246 u88 88),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2461,(R Z7399 u88 88),Z2461,Z2461⟩,Z3574⟩,⟨⟨(R u4 Z352 4),(R Z5260 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6614,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u120 Z2709 120),(R (R Z7655 u88 88) u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3854⟩,⟨⟨Z656,Z5585,Z656,Z656⟩,⟨Z2001,(R Z6852 u95 95),Z2001,Z2001⟩,(R u57 Z2921 57),Z4246⟩,⟨⟨Z966,Z5835,Z966,Z966⟩,⟨Z2274,(R Z7140 u95 95),Z2274,Z2274⟩,(R u64 Z3174 64),Z4688⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5108,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z6354 u88 88),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2493,Z7483,Z2493,Z2493⟩,Z3620⟩,⟨⟨(R u65 Z427 65),Z5295,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1787,(R Z6722 u95 95),Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z7727,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3885⟩,⟨⟨Z675,(R Z5691 u102 102),Z675,Z675⟩,⟨(R u121 Z2121 121),(R Z6923 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u121 Z2945 121) u122 122),Z4415⟩,⟨⟨(R u68 Z1004 68),Z5867,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2322,(R Z7234 u88 88),Z2322,Z2322⟩,(R u64 Z3267 64),(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5164,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z6430,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2576,(R Z7537 u95 95),Z2576,Z2576⟩,Z3733⟩,⟨⟨(R u4 Z551 4),(R Z5533 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1838 4),(R Z6767 u88 88),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z7777 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4024 u78 78)⟩,⟨⟨Z758,(R Z5730 u103 103),Z758,Z758⟩,⟨Z2198,(R Z6992 u95 95),Z2198,Z2198⟩,(R u121 Z3027 121),(R Z4548 u103 103)⟩,⟨⟨(R u117 Z1067 117),Z6018,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2364,(R Z7262 u95 95),Z2364,Z2364⟩,Z3380,(R Z4819 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4869 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z6184,Z1146,Z1146⟩,⟨(R u79 Z2437 79),Z7349,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3471⟩,⟨⟨Z310,(R Z5224 u103 103),Z310,Z310⟩,⟨Z1520,(R Z6534 u95 95),Z1520,Z1520⟩,⟨Z2665,Z7619,Z2665,Z2665⟩,Z3803⟩,⟨⟨Z607,Z5567,Z607,Z607⟩,⟨Z1939,(R (R Z6820 u88 88) u95 95),Z1939,Z1939⟩,⟨(R u120 Z2897 120),Z7843,(R u120 Z2897 120),(R u120 Z2897 120)⟩,Z4186⟩,⟨⟨Z903,Z5806,Z903,Z903⟩,⟨Z2242,Z7079,Z2242,Z2242⟩,Z3105,Z4656⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4895 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6280,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u64 Z2468 64),(R Z7423 u88 88),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3579⟩,⟨⟨(R u68 Z367 68),(R Z5267 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u1 Z1663 1),Z6644,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z7668 u88 88),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3873⟩,⟨⟨Z660,(R (R Z5656 u102 102) u103 103),Z660,Z660⟩,⟨Z2052,Z6875,Z2052,Z2052⟩,(R u57 Z2928 57),(R Z4374 u102 102)⟩,⟨⟨Z970,Z5840,Z970,Z970⟩,⟨(R u106 Z2281 106),Z7178,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R (R Z3207 u122 122) u128 128),Z4702⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5113,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u90 Z1340 90) u122 122),Z6394,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2502,(R Z7509 u88 88),Z2502,Z2502⟩,Z3651⟩,⟨⟨Z436,Z5301,Z436,Z436⟩,⟨(R Z1814 u103 103),Z6732,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2744 117),(R Z7737 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u79 Z735 79),(R Z5705 u102 102),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u106 Z2173 106),Z6946,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2999,(R Z4484 u102 102)⟩,⟨⟨(R u68 Z1016 68),Z5962,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2344,Z7242,Z2344,Z2344⟩,Z3331,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5171,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1439 96),Z6440,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2607 u122 122),(R Z7575 u88 88),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3739⟩,⟨⟨(R u4 Z560 4),(R Z5539 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1857 68),Z6774,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7782 u95 95),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R Z4038 u78 78)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5737 u103 103),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2210,(R Z7005 u95 95),Z2210,Z2210⟩,(R u121 Z3039 121),Z4596⟩,⟨⟨Z1088,Z6042,Z1088,Z1088⟩,⟨(R u106 Z2386 106),Z7283,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3388,(R Z4824 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4843 u78 78) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R Z6068 u95 95),Z1119,Z1119⟩,⟨Z2404,Z7303,Z2404,Z2404⟩,Z3422⟩,⟨⟨Z248,Z5177,Z248,Z248⟩,⟨Z1471,(R Z6470 u88 88),Z1471,Z1471⟩,⟨Z2613,Z7584,Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u68 Z574 68),Z5553,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1864 68),Z6783,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z7791 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4048 u78 78)⟩,⟨⟨(R u96 Z804 96),(R Z5751 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2222,Z7027,Z2222,Z2222⟩,(R u64 Z3070 64),Z4620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4880 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1178 u88 88),(R Z6200 u95 95),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R Z2448 u103 103),(R Z7364 u95 95),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3539⟩,⟨⟨(R u4 Z339 4),Z5232,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1541 96),(R Z6586 u95 95),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2694,(R Z7641 u88 88),Z2694,Z2694⟩,Z3823⟩,⟨⟨(R u79 Z639 79),Z5574,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1982,Z6835,Z1982,Z1982⟩,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z4222⟩,⟨⟨(R u27 Z935 27),Z5820,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z2264 u42 42),(R Z7115 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u117 Z3136 117) 121),Z4671⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4903 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u90 Z1317 90),Z6318,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u64 Z2474 64),(R Z7457 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3589⟩,⟨⟨Z387,Z5285,Z387,Z387⟩,⟨(R Z1734 u42 42),Z6692,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R Z7700 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3878⟩,⟨⟨Z665,(R Z5678 u102 102),Z665,Z665⟩,⟨Z2083,Z6897,Z2083,Z2083⟩,(R u121 Z2938 121),Z4396⟩,⟨⟨(R u4 Z982 4),Z5846,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2299,Z7217,Z2299,Z2299⟩,(R u64 Z3221 64),Z4725⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5142 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u27 Z1358 27),Z6410,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7522 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3691⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z5312,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u4 Z1822 4),Z6744,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z7759,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4004 u78 78) u102 102)⟩,⟨⟨(R u79 Z746 79),(R Z5719 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z6973 u88 88) u95 95),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u57 Z3010 57),(R Z4506 u102 102)⟩,⟨⟨(R u53 Z1038 53),Z5986,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2351,Z7252,Z2351,Z2351⟩,Z3351,(R Z4777 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4850 u78 78) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z6106,Z1127,Z1127⟩,⟨Z2412,(R Z7323 u95 95),Z2412,Z2412⟩,Z3428⟩,⟨⟨(R Z275 u78 78),Z5182,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1496 u95 95),Z6494,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2639,Z7594,Z2639,Z2639⟩,Z3784⟩,⟨⟨(R u68 Z586 68),Z5558,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u53 Z1877 53),Z6790,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2822 53),Z7810,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4162⟩,⟨⟨Z859,Z5793,Z859,Z859⟩,⟨Z2235,(R Z7059 u95 95),Z2235,Z2235⟩,Z3088,Z4632⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4884 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1183,Z6218,Z1183,Z1183⟩,⟨Z2458,Z7379,Z2458,Z2458⟩,Z3546⟩,⟨⟨(R u4 Z346 4),(R Z5250 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1571 27),Z6602,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u120 Z2703 120),(R (R Z7652 u88 88) u95 95),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3837⟩,⟨⟨Z653,Z5579,Z653,Z653⟩,⟨Z1990,Z6845,Z1990,Z1990⟩,(R u57 Z2917 57),Z4230⟩,⟨⟨Z950,Z5826,Z950,Z950⟩,⟨(R u106 Z2270 106),(R Z7128 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3158,Z4682⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5070,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u90 Z1326 90),Z6338,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2485,Z7476,Z2485,Z2485⟩,Z3595⟩,⟨⟨(R u65 Z415 65),Z5291,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1761 u102 102),Z6715,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2737 117),Z7708,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3882⟩,⟨⟨Z669,(R Z5685 u102 102),Z669,Z669⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6910,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2942 121),Z4404⟩,⟨⟨(R u4 Z989 4),Z5856,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2319,Z7224,Z2319,Z2319⟩,(R (R Z3261 u95 95) u128 128),Z4732⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5159,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1394,Z6422,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7534 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3725⟩,⟨⟨(R u79 Z532 79),(R Z5529 u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u4 Z1831 4),Z6760,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z7771 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4018 u78 78)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5725 u103 103),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z2189,Z6985,Z2189,Z2189⟩,(R u57 (R u27 Z3014 27) 57),(R Z4528 u103 103)⟩,⟨⟨(R u117 Z1062 117),Z6002,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2358,(R Z7259 u95 95),Z2358,Z2358⟩,Z3359,(R Z4782 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4857 u78 78) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z6158,Z1134,Z1134⟩,⟨(R Z2425 u15 15),(R Z7339 u88 88),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3456⟩,⟨⟨Z281,Z5191,Z281,Z281⟩,⟨Z1508,Z6508,Z1508,Z1508⟩,⟨Z2661,(R Z7601 u95 95),Z2661,Z2661⟩,Z3791⟩,⟨⟨(R u68 Z592 68),Z5564,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1917 117),(R Z6809 u95 95),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),Z7833,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4178⟩,⟨⟨(R u90 Z892 90),Z5799,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z2239,Z7071,Z2239,Z2239⟩,(R (R Z3101 u122 122) u128 128),Z4648⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4891 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z6253,Z1235,Z1235⟩,⟨(R u64 Z2462 64),Z7400,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3575⟩,⟨⟨(R u4 Z353 4),(R Z5261 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z6618,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u120 Z2710 120),(R (R Z7656 u88 88) u95 95),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3861⟩,⟨⟨Z657,Z5586,Z657,Z657⟩,⟨Z2003,(R Z6853 u95 95),Z2003,Z2003⟩,(R u57 Z2922 57),Z4248⟩,⟨⟨(R Z967 u91 91),Z5836,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2276,(R Z7141 u95 95),Z2276,Z2276⟩,Z3183,Z4690⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5109,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R u90 Z1337 90) u122 122),Z6358,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2495,Z7494,Z2495,Z2495⟩,Z3641⟩,⟨⟨(R u65 Z428 65),Z5296,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1789,Z6727,Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z7728,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3886⟩,⟨⟨Z678,(R Z5692 u102 102),Z678,Z678⟩,⟨(R u121 Z2126 121),Z6928,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2947 57),Z4416⟩,⟨⟨(R u68 Z1006 68),Z5868,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2323,(R Z7235 u88 88),Z2323,Z2323⟩,(R u64 Z3270 64),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5165,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z6432,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2581,(R Z7567 u88 88),Z2581,Z2581⟩,Z3735⟩,⟨⟨(R u4 Z554 4),(R Z5534 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),Z6768,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R Z7778 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4026 u78 78)⟩,⟨⟨(R Z780 u15 15),(R Z5731 u103 103),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z2200,Z6997,Z2200,Z2200⟩,(R u121 Z3028 121),(R Z4550 u103 103)⟩,⟨⟨Z1070,Z6020,Z1070,Z1070⟩,⟨Z2368,Z7268,Z2368,Z2368⟩,Z3382,(R Z4820 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4873 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R Z6186 u88 88),Z1151,Z1151⟩,⟨Z2439,Z7350,Z2439,Z2439⟩,Z3489⟩,⟨⟨(R u79 Z315 79),Z5226,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z6538,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2666,(R (R Z7634 u88 88) u95 95),Z2666,Z2666⟩,Z3805⟩,⟨⟨Z609,Z5569,Z609,Z609⟩,⟨Z1942,(R Z6824 u88 88),Z1942,Z1942⟩,(R (R u120 Z2906 120) u128 128),Z4198⟩,⟨⟨(R u90 Z905 90),Z5814,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2247,(R Z7098 u95 95),Z2247,Z2247⟩,(R u57 (R u53 Z3110 53) 57),Z4666⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4896 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6282,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u64 Z2470 64),(R Z7430 u88 88),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3581⟩,⟨⟨(R u68 Z371 68),Z5277,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u65 Z1698 65),Z6646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z7678 u88 88),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3874⟩,⟨⟨Z661,(R (R Z5661 u102 102) u103 103),Z661,Z661⟩,⟨(R Z2053 u56 56),Z6878,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2929 57),(R Z4380 u103 103)⟩,⟨⟨(R u4 Z973 4),Z5841,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2284 106),Z7184,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3208 u128 128),Z4704⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5114,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u27 Z1344 27),(R Z6402 u88 88),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2503 u128 128),(R Z7510 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3671⟩,⟨⟨Z440,Z5302,Z440,Z440⟩,⟨Z1815,Z6733,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z7738 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u79 Z736 79),(R Z5706 u102 102),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z2175 106),Z6952,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3000 57),(R Z4486 u102 102)⟩,⟨⟨(R Z1018 u88 88),Z5966,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2346,Z7244,Z2346,Z2346⟩,Z3335,(R (R Z4772 u78 78) u102 102)⟩⟩,⟨⟨⟨Z225,Z5172,Z225,Z225⟩,⟨Z1447,(R Z6450 u88 88),Z1447,Z1447⟩,⟨(R Z2608 u122 122),(R Z7576 u88 88),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3741⟩,⟨⟨(R u4 Z561 4),(R Z5540 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),Z6775,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),(R Z7784 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4040 u78 78)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5741 u103 103),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2215,(R Z7006 u95 95),Z2215,Z2215⟩,(R Z3050 u91 91),Z4598⟩,⟨⟨Z1090,Z6050,Z1090,Z1090⟩,⟨(R (R Z2398 u78 78) u102 102),Z7287,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3390,(R Z4825 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4846 u78 78) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u88 88),Z6070,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2406,Z7304,Z2406,Z2406⟩,Z3424⟩,⟨⟨Z249,Z5178,Z249,Z249⟩,⟨Z1472,(R Z6474 u88 88),Z1472,Z1472⟩,⟨Z2623,Z7586,Z2623,Z2623⟩,Z3775⟩,⟨⟨(R u68 Z577 68),Z5554,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1865,(R Z6784 u95 95),Z1865,Z1865⟩,⟨(R u53 Z2819 53),(R Z7792 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4122⟩,⟨⟨(R u1 Z814 1),(R Z5752 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2224,Z7049,Z2224,Z2224⟩,(R u64 Z3071 64),Z4624⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4881 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6202,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2454,(R Z7365 u95 95),Z2454,Z2454⟩,Z3540⟩,⟨⟨(R u4 Z340 4),Z5233,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1564 27),(R Z6588 u95 95),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u120 Z2697 120),(R (R Z7643 u88 88) u95 95),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3830⟩,⟨⟨(R u79 Z640 79),Z5575,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1984,Z6836,Z1984,Z1984⟩,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4224⟩,⟨⟨Z940,Z5821,Z940,Z940⟩,⟨(R Z2266 u42 42),(R Z7119 u95 95),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3142 117) 121),Z4672⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5059,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u90 Z1320 90),Z6322,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2476,(R Z7458 u95 95),Z2476,Z2476⟩,Z3591⟩,⟨⟨(R u1 Z389 1),Z5286,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1738 u42 42),Z6694,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2732 53),(R Z7701 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3879⟩,⟨⟨Z666,(R Z5679 u102 102),Z666,Z666⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2939 121),Z4398⟩,⟨⟨(R u4 Z984 4),Z5850,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2306,(R Z7218 u95 95),Z2306,Z2306⟩,Z3237,Z4726⟩⟩,⟨⟨⟨Z175,(R Z5146 u103 103),Z175,Z175⟩,⟨(R u27 Z1363 27),(R Z6414 u95 95),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7527,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3696⟩,⟨⟨Z493,(R (R Z5521 u102 102) u103 103),Z493,Z493⟩,⟨(R u4 Z1825 4),Z6745,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),Z7760,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R u79 Z749 79),(R Z5722 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6978 u88 88),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u57 Z3011 57),(R Z4508 u102 102)⟩,⟨⟨(R u117 Z1053 117),Z5989,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2352,Z7253,Z2352,Z2352⟩,Z3353,(R Z4778 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4851 u78 78) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1128 u88 88),Z6110,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2413,Z7328,Z2413,Z2413⟩,Z3441⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z5184,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1498,(R Z6498 u95 95),Z1498,Z1498⟩,⟨Z2648,(R Z7598 u95 95),Z2648,Z2648⟩,Z3786⟩,⟨⟨(R u68 Z587 68),Z5559,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1879 53),Z6798,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7823,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z4166⟩,⟨⟨Z864,Z5794,Z864,Z864⟩,⟨Z2236,Z7064,Z2236,Z2236⟩,Z3098,Z4638⟩⟩,⟨⟨⟨Z88,(R Z4886 u78 78),Z88,Z88⟩,⟨Z1185,Z6224,Z1185,Z1185⟩,⟨Z2459,Z7388,Z2459,Z2459⟩,Z3547⟩,⟨⟨(R u4 Z347 4),(R Z5257 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1644 96),Z6606,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u120 Z2704 120),(R (R Z7653 u88 88) u95 95),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3839⟩,⟨⟨Z654,Z5580,Z654,Z654⟩,⟨Z1995,(R Z6850 u95 95),Z1995,Z1995⟩,(R u57 Z2918 57),Z4232⟩,⟨⟨Z956,Z5827,Z956,Z956⟩,⟨(R u106 Z2271 106),Z7133,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u64 Z3169 64),Z4683⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5072,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u90 Z1328 90),Z6340,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2487,Z7479,Z2487,Z2487⟩,Z3596⟩,⟨⟨(R u65 Z418 65),Z5292,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,Z6716,Z1765,Z1765⟩,⟨(R u117 Z2738 117),Z7719,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3883⟩,⟨⟨Z670,(R Z5686 u102 102),Z670,Z670⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6913,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2943 121),Z4410⟩,⟨⟨(R u4 Z990 4),Z5861,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2320,(R (R Z7229 u88 88) u95 95),Z2320,Z2320⟩,(R Z3263 u95 95),(R (R Z4756 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5162,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u27 Z1404 27),Z6424,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7535 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3727⟩,⟨⟨(R Z543 u91 91),(R Z5530 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1834 4),Z6761,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R Z7772 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4020 u78 78)⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z5726 u103 103),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z2194,Z6987,Z2194,Z2194⟩,(R u57 (R u27 Z3015 27) 57),(R Z4530 u103 103)⟩,⟨⟨(R u117 Z1064 117),Z6006,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2362,(R Z7260 u95 95),Z2362,Z2362⟩,Z3373,(R Z4783 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4858 u78 78) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z6174,Z1135,Z1135⟩,⟨(R u79 Z2431 79),(R Z7340 u88 88),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3469⟩,⟨⟨(R Z302 u15 15),Z5192,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1509,Z6518,Z1509,Z1509⟩,⟨Z2662,(R Z7602 u95 95),Z2662,Z2662⟩,Z3792⟩,⟨⟨Z595,Z5565,Z595,Z595⟩,⟨Z1929,Z6814,Z1929,Z1929⟩,⟨(R u117 Z2845 117),Z7834,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4182⟩,⟨⟨(R u90 Z895 90),Z5800,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2240,(R Z7073 u95 95),Z2240,Z2240⟩,(R Z3102 u122 122),Z4650⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4892 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6260 u95 95),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u64 Z2464 64),Z7407,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3577⟩,⟨⟨(R u68 Z361 68),(R Z5265 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6622,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2716,(R (R Z7657 u88 88) u95 95),Z2716,Z2716⟩,Z3866⟩,⟨⟨Z658,(R (R Z5654 u102 102) u103 103),Z658,Z658⟩,⟨Z2030,(R Z6854 u95 95),Z2030,Z2030⟩,(R u57 Z2926 57),Z4250⟩,⟨⟨(R Z968 u91 91),Z5837,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2279 106),(R Z7142 u95 95),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3205 u122 122) u128 128),Z4692⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5110,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6370,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2498,Z7499,Z2498,Z2498⟩,Z3642⟩,⟨⟨(R u65 Z430 65),Z5297,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1790,Z6728,Z1790,Z1790⟩,⟨(R u117 Z2742 117),(R Z7733 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3966⟩,⟨⟨(R u79 Z732 79),(R Z5696 u102 102),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u121 Z2128 121),Z6929,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2948 57),Z4418⟩,⟨⟨(R u68 Z1010 68),Z5954,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2325,Z7238,Z2325,Z2325⟩,(R u64 Z3276 64),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5166,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6434,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2582,(R (R Z7569 u88 88) u95 95),Z2582,Z2582⟩,Z3737⟩,⟨⟨(R u4 Z555 4),(R Z5535 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),Z6769,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7779 u95 95),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R Z4030 u78 78)⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5735 u103 103),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z2204,Z6998,Z2204,Z2204⟩,(R u121 Z3036 121),(R Z4552 u103 103)⟩,⟨⟨Z1076,Z6021,Z1076,Z1076⟩,⟨(R u106 Z2375 106),Z7274,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3384,(R Z4821 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4874 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,(R Z6188 u88 88),Z1155,Z1155⟩,⟨(R u79 Z2440 79),(R Z7353 u95 95),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3506⟩,⟨⟨(R Z330 u103 103),Z5227,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1530 96),(R Z6570 u95 95),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2668,(R Z7638 u88 88),Z2668,Z2668⟩,Z3806⟩,⟨⟨(R Z621 u15 15),Z5570,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1945,(R Z6825 u88 88),Z1945,Z1945⟩,(R (R u120 (R Z2907 u88 88) 120) u128 128),Z4200⟩,⟨⟨(R u90 Z908 90),Z5815,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2248,Z7103,Z2248,Z2248⟩,(R u57 (R u53 Z3116 53) 57),Z4668⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4897 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),(R Z6302 u88 88),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u64 Z2471 64),Z7440,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3583⟩,⟨⟨(R u68 Z373 68),Z5278,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1706,Z6658,Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R Z7688 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3875⟩,⟨⟨Z662,(R (R Z5662 u102 102) u103 103),Z662,Z662⟩,⟨(R u120 Z2073 120),Z6886,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2935 121),Z4388⟩,⟨⟨(R u4 Z976 4),Z5842,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2287,Z7198,Z2287,Z2287⟩,Z3211,Z4708⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5131 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u27 Z1346 27),(R Z6404 u88 88),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2504 u128 128),(R Z7513 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3675⟩,⟨⟨(R Z461 u26 26),Z5305,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1816 u103 103),(R Z6736 u88 88),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2747 117),(R Z7739 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u79 Z738 79),(R Z5707 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u106 Z2177 106),(R Z6962 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3001 57),(R Z4488 u102 102)⟩,⟨⟨Z1023,Z5970,Z1023,Z1023⟩,⟨Z2347,Z7245,Z2347,Z2347⟩,Z3337,(R (R Z4773 u78 78) u103 103)⟩⟩,⟨⟨⟨Z228,Z5173,Z228,Z228⟩,⟨Z1450,(R (R Z6460 u88 88) u95 95),Z1450,Z1450⟩,⟨Z2609,Z7578,Z2609,Z2609⟩,Z3754⟩,⟨⟨(R u4 Z563 4),(R Z5541 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1860 68),Z6776,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2786 117),(R Z7787 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4042 u78 78)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5742 u103 103),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2216,Z7009,Z2216,Z2216⟩,Z3052,Z4610⟩,⟨⟨Z1093,Z6052,Z1093,Z1093⟩,⟨Z2401,Z7288,Z2401,Z2401⟩,Z3412,(R (R (R Z4838 u78 78) u102 102) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19653 ok19653)
