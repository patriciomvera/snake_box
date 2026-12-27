import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32262 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309861) (lf 7969930285327948841008) (lf 155653)) (node (lf 12013838499) (lf 119855828107354) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 139651667968076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1044959921408114758) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646761) (lf 3457383) (lf 1153049061244076102) (lf 1646761)) (node (lf 12550774955) (lf 1144016570537721914) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 9298239977124063477814) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 7010591488410552565774) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 10604290168) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 7896044227642150830124) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 9298122896727891165262) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 1153040261929697302) (lf 679987) (lf 679987))) (node (node (lf 10671579275) (lf 16912523388) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021037) (lf 1080976068271767598) (lf 139100906021037) (lf 139100906021037)) (node (lf 745557) (lf 1022425976594284558) (lf 745557) (lf 745557)) (node (lf 14093884496544902398014) (lf 1153040262600785952) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3309873) (lf 7674701319752812838968) (lf 1138823)) (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 17046683732) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1153002877862707212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 119857371365460) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 8043744288718243676218) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 8191075026037589147668) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243006692703223812) (lf 94567060668460) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107957927) (lf 1135001672419541036) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 119854821228628) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 1153035864151556122) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684845197) (lf 102263641767994) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866551) (lf 981902372551442478) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604047) (lf 1022407285701640218) (lf 8523604047) (lf 8523604047)) (node (lf 141304291885296) (lf 6789194543922755797030) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1155205) (lf 3473729) (lf 7969849227131725791292) (lf 1155205)) (node (lf 1035927981128999046) (lf 138549069316142) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012101) (lf 139653278580836) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 1153018271025725452) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 126454441377894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 963882476215369804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 1153035863748902932) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 126452897726510) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 9372026947921477763116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 981902374564741206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7969786161343779700768) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014166282391) (lf 112159246712908) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094042145) (lf 102266795671606) (lf 4094042145) (lf 4094042145)) (node (lf 1004422578034032798) (lf 1022420480512458788) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326217) (lf 1153025969352065062) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3244369) (lf 8191291221909447508030) (lf 598041)) (node (lf 15637749927) (lf 927841589400289334) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 8043708257722201391158) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 6493974567954688507918) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 1294341) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 102266124582956) (lf 3288702993) (lf 3288702993)) (node (lf 132505178595473) (lf 8486529206778466173004) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 7674638250666331865110) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805780631) (lf 688135) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 981884780365135918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374549144) (lf 9372081016405773746266) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072827) (lf 1153024869437767712) (lf 2072827) (lf 2072827))) (node (node (lf 8191075032088930599054) (lf 126452897726548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926090784102505085681668) (lf 119859250413626) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 1022425979681292348) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 7969840213335401267248) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3260711) (lf 8191327243009885143088) (lf 548871)) (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 125358150811726) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 1022439175163199568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3309929) (lf 8560289163674697580624) (lf 1812045835)) (node (lf 837764100167843978) (lf 1080976071359070284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936861435992506508) (lf 9298077849736501100602) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501005) (lf 1153029266276384782) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422740499) (lf 139648581017726) (lf 3422740499) (lf 3422740499)) (node (lf 12550824099) (lf 9297996777246626889772) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 9298185947122674466894) (lf 5704818709) (lf 5704818709)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251))) (node (node (lf 14698111123) (lf 837769595309211702) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 963883575726948398) (lf 1564735) (lf 1564735)) (node (lf 8389353557) (lf 140754333843470) (lf 8389353557) (lf 8389353557)) (node (lf 141304358953151) (lf 1153012775078117412) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204363) (lf 3473719) (lf 7969876246530466807864) (lf 1204363)) (node (lf 56628540203047) (lf 94568603566124) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 138552827412566) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 6493974566855176880140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 138549069316180) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 9371909862027747311674) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 7674638249566820237332) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 1089582) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 963864886311043116) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 1080989262411497556) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 1153049058291286042) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684796045) (lf 1080966174210916410) (lf 12684796045) (lf 12684796045)) (node (lf 139650796044470) (lf 1035947767908483118) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364418639) (lf 1044959918455324698) (lf 69825364418639) (lf 69825364418639)) (node (lf 3187075) (lf 8560081975002093977638) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1153030368875036732) (lf 1105927)) (node (lf 3288670247) (lf 13825720398) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 16107110512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 1153025967607234572) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994343) (lf 139648580960376) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465229) (lf 1080976068271833164) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510992464) (lf 7010456384819777716246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 9060679726) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 13690830894) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 1080981566367072342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 6936804522011184791584) (lf 17114783927) (lf 17114783927))) (node (node (lf 122608365609119) (lf 963883579015348302) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441185969645944864) (lf 117659958689846) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 778329) (lf 1022424878693253158) (lf 778329) (lf 778329)) (node (lf 3260685) (lf 8191327237512327004198) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3424599) (lf 1153043563148984382) (lf 1253511)) (node (lf 12416589993) (lf 1035927980457377846) (lf 12416589993) (lf 12416589993)) (node (lf 8043708269824413548682) (lf 1135007169977679926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958115) (lf 8560009904213916385294) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 100066162434102) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 941365585509941392) (lf 1135019264605880396) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445818464107210014928) (lf 1153022669743390742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416393365) (lf 14630821978) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276715) (lf 1135007169977434158) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564262040) (lf 1135033558257041510) (lf 14564262040) (lf 14564262040)) (node (lf 2072701) (lf 1153025968949411872) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 139647037456468) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 12483231802) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 140754334220348) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 7674701315354766327856) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 1153043562209460272) (lf 286739)) (node (lf 10773348921001831055364) (lf 1144039658738401380) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044291) (lf 139651802185806) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1044959922616074328) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403029131) (lf 3285391) (lf 1153049062452035672) (lf 10403029131)) (node (lf 26941055082509) (lf 113260301549646) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 8855364999165921312826) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980517101) (lf 8191327224318187470862) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161191059) (lf 11543085061) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 9371864818334892130348) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775721031) (lf 981902372551442516) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 8560081968405024210970) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 981884783385329718) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 1135020364117164078) (lf 4228309039) (lf 4228309039)) (node (lf 1024077) (lf 1022424877485293588) (lf 1024077) (lf 1024077)) (node (lf 140204310257855) (lf 7231952429390097743908) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8191291218610912624696) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1135001674701570092) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 131956025983066) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 1153009474932572172) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758472331) (lf 3473785) (lf 13758472331) (lf 13758472331)) (node (lf 103915728511117) (lf 117658348355670) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439695047) (lf 9298194943326812946490) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 7969822183543728963604) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777044238889312262) (lf 112159112134702) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 8855419034664868462636) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 126451891093588) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 7969741125347505913888) (lf 8523817079) (lf 8523817079))) (node (node (lf 103364831690892) (lf 927853682484691020) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228358201) (lf 1144034160575987758) (lf 4228358201) (lf 4228358201)) (node (lf 140202699612367) (lf 1022420480244023328) (lf 140202699612367) (lf 140202699612367)) (node (lf 3514795) (lf 7674674288259443916838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3211591) (lf 8191327249606954909756) (lf 581639)) (node (lf 3825541157) (lf 15302115428) (lf 3825541157) (lf 3825541157)) (node (lf 5302214723) (lf 17046683768) (lf 5302214723) (lf 5302214723)) (node (lf 1007725) (lf 8191327223218675843084) (lf 1007725) (lf 1007725))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 94563637510188) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 8043744298613848326220) (lf 5436448785) (lf 5436448785)) (node (lf 13577312604388730732592) (lf 7969714098252183502870) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 12214919222) (lf 5972893719) (lf 5972893719)) (node (lf 12416630952) (lf 16107044910) (lf 12416630952) (lf 12416630952)) (node (lf 5973401673) (lf 9372081014206750490710) (lf 5973401673) (lf 5973401673)) (node (lf 66527500640313) (lf 8191183119025716002848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014032031887) (lf 1080977169327194190) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624713411) (lf 131953610063926) (lf 13624713411) (lf 13624713411)) (node (lf 6376071201) (lf 1044959919931719728) (lf 6376071201) (lf 6376071201)) (node (lf 3211535) (lf 7010591507102250238000) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3318163) (lf 1153040265016705092) (lf 1253509)) (node (lf 1400875) (lf 1144014371514466358) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 9298122883533751631926) (lf 5167996941) (lf 5167996941)) (node (lf 1859755) (lf 1153012773601722382) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 113260301967438) (lf 11879456911) (lf 11879456911)) (node (lf 131953275011240) (lf 11543707692) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728595) (lf 981897974504915022) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 8191210135125922136086) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14564139161) (lf 15301910628) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 963872580610506798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 1022431474018287628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975724) (lf 7674737335355692335136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805829785) (lf 1080981567239487574) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 13690896460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280644) (lf 1022431477776384068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162395) (lf 1153025970023153712) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 8191201146618365050936) (lf 1138821)) (node (lf 8412490009117514285188) (lf 126452897874022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 15435874388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 140752723886174) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 113260301844558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1080966172667183162) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 1153003977911222292) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 94567060373548) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 981879282807242796) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1144031961552699476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 1153024869035114522) (lf 1859763) (lf 1859763))) (node (node (lf 10805797005) (lf 100064618807350) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705591) (lf 131948912214062) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376087631) (lf 1022424877619511318) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099197104318) (lf 1153030367264423972) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 106501) (lf 3350935) (lf 1153040264211398712) (lf 106501)) (node (lf 127005875298467) (lf 112160789856302) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 126459138850916) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 7674638245168773726220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758734477) (lf 3375485) (lf 13758734477) (lf 13758734477)) (node (lf 130303739076749) (lf 1135026963469008986) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 9372080998813587701818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 1153024868632461332) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488019) (lf 117653515911175) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1135039055815114836) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 7010555469509138186272) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615247) (lf 981896878013235276) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325409) (lf 1144046255204073518) (lf 4228325409) (lf 4228325409)) (node (lf 122609976598687) (lf 1022435873407041568) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211529) (lf 7010609516003201613862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3440975) (lf 1153029269497610302) (lf 1630343)) (node (lf 7046897705) (lf 16912728188) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 918834385179476022) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 1153002877996924942) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 126452897726469) (lf 1140973581) (lf 1140973581)) (node (lf 3288719405) (lf 94566053429292) (lf 3288719405) (lf 3288719405)) (node (lf 114912858317001) (lf 8855419052257054507084) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 6936723451720333836310) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825475609) (lf 13825515598) (lf 3825475609) (lf 3825475609)) (node (lf 12416516248) (lf 837769590141796398) (lf 12416516248) (lf 12416516248)) (node (lf 8120901717) (lf 9298194960918998990938) (lf 8120901717) (lf 8120901717)) (node (lf 1024123) (lf 7674692299359418548256) (lf 1024123) (lf 1024123))) (node (node (lf 122606218043535) (lf 117656670355540) (lf 122606218043535) (lf 122606218043535)) (node (lf 8338874188302428700867) (lf 112162668904506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 663585) (lf 972878681226281016) (lf 663585) (lf 663585)) (node (lf 3178773) (lf 8191183127821809025072) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1153035867104346182) (lf 1384593)) (node (lf 3959775267) (lf 963872585442574394) (lf 3959775267) (lf 3959775267)) (node (lf 5436448781) (lf 9298140897932261146678) (lf 5436448781) (lf 5436448781)) (node (lf 1941613) (lf 7969786151448175050766) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 119857371734106) (lf 14026940557) (lf 14026940557)) (node (lf 1080961228892078224) (lf 819749695819005996) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 1144027563506171982) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 1153030366324899862) (lf 958515) (lf 958515))) (node (node (lf 1270064574753816586) (lf 16107233392) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107771) (lf 1135009369000722478) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331868826) (lf 1022401787338113038) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1139548161054703804) (lf 8560226086891635212320) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 1135024762902249558) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 126457528238156) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644005) (lf 140752723673156) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 7674737344151785357360) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 8191291214212866113584) (lf 548869)) (node (lf 11476983971) (lf 1135026961187028997) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 13825114190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 140750776721478) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7379454317793767374980) (lf 3539303) (lf 8191327260602071187536) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 927853684028194892) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 918836584202731578) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 1153022669206519822) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 10604306552) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 8043618180232095678508) (lf 12550856883) (lf 12550856883)) (node (lf 5973385285) (lf 9371909873022863589454) (lf 5973385285) (lf 5973385285)) (node (lf 111830139851395718072385586) (lf 1153043560464629782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550660251) (lf 16912539772) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 112158239719470) (lf 16980091067) (lf 16980091067)) (node (lf 745549) (lf 1022431474152505358) (lf 745549) (lf 745549)) (node (lf 14093884496544365527102) (lf 8560289137286418513952) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3359031) (lf 7969849224932702535736) (lf 1204359)) (node (lf 30239724216359) (lf 138547525812344) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 119861129461846) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1153003977374351372) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 126454441230420) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945547) (lf 8855401027962940342330) (lf 122609573945547) (lf 122609573945547)) (node (lf 1957999) (lf 8560009907512451268628) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 1135001673158066220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 1144008871808499756) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1135026961187029076) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 8191327230915257237530) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805747853) (lf 963872583899070522) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866527) (lf 1035945568885194798) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938767) (lf 1022424877887946778) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249059056) (lf 6936768496512700645414) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1220741) (lf 3522881) (lf 1153025970828460092) (lf 1220741)) (node (lf 1035927981061849222) (lf 12215107638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 131956831289446) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461608) (lf 7231952416195958210572) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961593089371192508422) (lf 3539325) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 1135039058096914544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 981896874993287244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 1153040261795479572) (lf 17114718415) (lf 17114718415))) (node (node (lf 7895918115861830975622) (lf 131950321729582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1135001672419835948) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9298140915524447191126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8191147090228696973344) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606352326807) (lf 1135019265344110668) (lf 122606352326807) (lf 122606352326807)) (node (lf 3825606689) (lf 112162400469046) (lf 3825606689) (lf 3825606689)) (node (lf 1144036915530088606) (lf 1022424878559035428) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178765) (lf 1153030367398641702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3342673) (lf 1153035866567475262) (lf 598057)) (node (lf 11879653541) (lf 100066162016310) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 981884780365381686) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 7674566188674247294990) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 1294469) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 112161729380396) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 1026932873280389196) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 1153018271696814102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416393367) (lf 1106004) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1035927976698888238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564376728) (lf 9371981942711529554020) (lf 14564376728) (lf 14564376728)) (node (lf 2089211) (lf 7674701306558673305632) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140627843104918) (lf 131950455947348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 125356808634426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 1022435875286089788) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 8191201142220318539824) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 8560262124484747264048) (lf 155659)) (node (lf 1351717) (lf 125353252028516) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 126457662455886) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 1044959922079203408) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3359083) (lf 1153043564356943952) (lf 1812062219)) (node (lf 1417261) (lf 112160790216780) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9371864826031473524794) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 1153030365788028942) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 139648581034110) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 102762974708232082422267924) (lf 9298194954321929224270) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 8560009910810986151962) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 927841587856785462) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 981897974504865838) (lf 4228341815) (lf 4228341815)) (node (lf 8389353549) (lf 1022401787740766228) (lf 8389353549) (lf 8389353549)) (node (lf 141304358887647) (lf 6789194542823244169252) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335435) (lf 3522871) (lf 1153029269094957112) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 11544018988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 139652339056726) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 7674566187574735667212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915728511141) (lf 139648580960340) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606508239) (lf 8855419042361449857082) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584210991) (lf 8191147083631627206676) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256632912558071889926) (lf 1105966) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 9298122878036193493036) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 125352379449428) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 1153011675298037792) (lf 7852564565) (lf 7852564565))) (node (node (lf 846764701211852940) (lf 102263642062906) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1144019321196298398) (lf 1080983764853276718) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610245099727) (lf 1022407286104293408) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195139) (lf 1153018272770555942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3227973) (lf 7969930291925018607676) (lf 122887)) (node (lf 3825541159) (lf 1294420) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 1153029266142167052) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189316623) (lf 11543101484) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 112158239785036) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 1153006177068728342) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 138547525812270) (lf 1677910037) (lf 1677910037)) (node (lf 8120639513) (lf 688174) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 9298239994716249522262) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7010591498306157215776) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 981897977524863054) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 119858981978166) (lf 1597507) (lf 1597507)) (node (lf 778321) (lf 1022435873809694758) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 1153040263003439142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3473751) (lf 1153049060707205182) (lf 1384583)) (node (lf 15637815465) (lf 1080963976731164726) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 8043744286519220420662) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 1153009475066789902) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 102265185689658) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 119858310889516) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118928) (lf 1144026463994839116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9445818464107210014896) (lf 7010609507207108591638) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14563877013) (lf 14630469639) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 1144014369366392878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1144040757646000230) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 7674728328156437577760) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 981902375571374166) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 138550948364346) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 1022424880303865918) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 7969849220534656024624) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 1153049059767681072) (lf 548883)) (node (lf 95119098552483) (lf 1080990363332509798) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023109831) (lf 14362001492) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288199) (lf 140751984681048) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476770955) (lf 3375473) (lf 1153049062854688862) (lf 11476770955)) (node (lf 33538393350157) (lf 963883580558852174) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 1153040261392826382) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 11543814188) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 8412643133699505373228) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 1080981565829988436) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 1153018271965249562) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 1026920779659116598) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 117653516222510) (lf 8523341879) (lf 8523341879)) (node (lf 8389304397) (lf 1022435872601735188) (lf 8389304397) (lf 8389304397)) (node (lf 9445881521099734106334) (lf 1153022670682914852) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3440955) (lf 1153035866164822072) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1294382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159881) (lf 14630715482) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 1153011673955860492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 1135024764445753430) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 9298239979323086733370) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 1153022669609173012) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777044238822162438) (lf 112159246352430) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 981879284820557868) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 1135033558256894036) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 1153012774809681952) (lf 8121147495) (lf 8121147495))) (node (node (lf 103364428988556) (lf 112159246417996) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358193) (lf 1135033558256893998) (lf 4228358193) (lf 4228358193)) (node (lf 122610245034143) (lf 1022424878290599968) (lf 122610245034143) (lf 122610245034143)) (node (lf 3547567) (lf 8191183122324250886182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3227975) (lf 1153040264479834172) (lf 1171591)) (node (lf 7046766629) (lf 15436333158) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 139654889193596) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1153040261258608652) (lf 892971) (lf 892971))) (node (node (lf 927820697673220230) (lf 1089543) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91277957943850287122169894) (lf 963864884029014060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965257) (lf 963882478497087564) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 8191075027137100775446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797333) (lf 12483338298) (lf 2214797333) (lf 2214797333)) (node (lf 12416630936) (lf 983086) (lf 12416630936) (lf 12416630936)) (node (lf 8120901719) (lf 8486529214475047567450) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164312) (lf 8560118000500578123808) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122606218076303) (lf 113258758340686) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161584323) (lf 12214796342) (lf 14161584323) (lf 14161584323)) (node (lf 6376005665) (lf 140752723509296) (lf 6376005665) (lf 6376005665)) (node (lf 3244303) (lf 7231952435987167510576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3490145) (lf 1153043563551637572) (lf 1384581)) (node (lf 3154485291) (lf 918836589168787514) (lf 3154485291) (lf 3154485291)) (node (lf 5436448837) (lf 8486484158687564480566) (lf 5436448837) (lf 5436448837)) (node (lf 2056363) (lf 6936768483318561112078) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 10604306516) (lf 14026940559) (lf 14026940559)) (node (lf 1080961228892078224) (lf 138550008840236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839167571) (lf 1080977167783460942) (lf 5839167571) (lf 5839167571)) (node (lf 9445818463007429755056) (lf 1153025968278323222) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 981886979388424238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 1022435872064864268) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345131196) (lf 1153030366995988512) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805829777) (lf 1080981567373705302) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649892996) (lf 117661435084876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280612) (lf 1022435875822960708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 8560136028093227171896) (lf 1204357)) (node (lf 1026913085091496068) (lf 1135033558995271782) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 16107044948) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 140754334498910) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 1135020366399242318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 102262635135034) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676909) (lf 1153006176934510612) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 981879285827190828) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1035922479140995116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1026940568519524436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 7305766421785276301338) (lf 1728691) (lf 1728691))) (node (node (lf 12684894363) (lf 1135007170716205110) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705583) (lf 8053751854) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604059) (lf 1022425977131155478) (lf 8523604059) (lf 8523604059)) (node (lf 9408965512754617893054) (lf 1153035864822644772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3375425) (lf 1153043562746331192) (lf 172037)) (node (lf 819747502366670982) (lf 113260301500462) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012103) (lf 131956697071716) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 7969786150348663422988) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 1144034162723766362) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 8412643151291691417676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 1153025968144105492) (lf 17114734831) (lf 17114734831))) (node (node (lf 118208171532435) (lf 117656804573230) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1035922480349102124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 138546787582036) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 7231916398394055458848) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014166282395) (lf 1026932874287022156) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 138546787581998) (lf 4228259873) (lf 4228259873)) (node (lf 140202699579551) (lf 1022439171941974048) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227913) (lf 1153024869840420902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3490127) (lf 7969885257028256448574) (lf 204817)) (node (lf 11342766245) (lf 17046945918) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 8043699250522946633782) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 8191029986742780477454) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 8926461959) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688749) (lf 1135001672419229740) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595533) (lf 981896877006602316) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 7674593214670058078230) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972959257) (lf 13825531982) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 918834384642424878) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 9371981937213971415130) (lf 8120901705) (lf 8120901705)) (node (lf 1040507) (lf 7969840204539308245024) (lf 1040507) (lf 1040507))) (node (node (lf 122608365592727) (lf 117656804573268) (lf 122608365592727) (lf 122608365592727)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 5973352481) (lf 1044959920468590648) (lf 5973352481) (lf 5973352481)) (node (lf 3195157) (lf 8560118009296671146032) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3359079) (lf 8191327255104513048646) (lf 1646737)) (node (lf 3959775243) (lf 981886983952089146) (lf 3959775243) (lf 3959775243)) (node (lf 59928820162573) (lf 9371927874227233570870) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194661) (lf 8191147080333092323342) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 125354929872996) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 9297978762848117375020) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8043744299713359953998) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 8191291199919214952470) (lf 974947) (lf 974947))) (node (node (lf 1270064576834265106) (lf 1089656) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723570860077) (lf 1144016568389681198) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967331803290) (lf 1022420479036063758) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089087) (lf 1153035864554209312) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 1035947770123173978) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 131955086458956) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 7969885249331675054128) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 8560226095687728234544) (lf 90119)) (node (lf 12013854883) (lf 1135026961925505114) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 140752723689542) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 3178857) (lf 8560262142076933308496) (lf 1138699)) (node (lf 12550758563) (lf 112160789921868) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 8043699252721969889338) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 1153024868229808142) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 138549069316101) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 8855274919476792344620) (lf 12282388643) (lf 12282388643)) (node (lf 5973385237) (lf 9298140911126400680014) (lf 5973385237) (lf 5973385237)) (node (lf 2023669) (lf 1153049058022850582) (lf 2023669) (lf 2023669))) (node (node (lf 14698143899) (lf 17046741118) (lf 14698143899) (lf 14698143899)) (node (lf 16980091053) (lf 1135019264605519918) (lf 16980091053) (lf 16980091053)) (node (lf 1024091) (lf 1022439170734014478) (lf 1024091) (lf 1024091)) (node (lf 115457101795695841518534718) (lf 1153043561135718432) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3408183) (lf 8191210153817619808312) (lf 1335431)) (node (lf 56628003282983) (lf 139646433427463) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 131955757547606) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 6493947545257412608012) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 131951999451220) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 963872582892437562) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 1153009475469443092) (lf 7584211047) (lf 7584211047))) (node (node (lf 1243039678253408260) (lf 1144008872278605868) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015777091751) (lf 8043744281021662281772) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1144034160575987796) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131093) (lf 1153040262198132762) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684894357) (lf 981886982408585274) (lf 12684894357) (lf 12684894357)) (node (lf 140200551833759) (lf 117655797940270) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451415) (lf 1022425977399590938) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249042672) (lf 7010555472807673069606) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1351813) (lf 3547567) (lf 7969876248729490063420) (lf 1351813)) (node (lf 1384489) (lf 12483543098) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 138553901154406) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 1153022669072302092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 1144046257351671920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1026932871938080844) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1153043560330412052) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 131950455947310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 12214255662) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 9371927891819419615318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8560081971703559094304) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 1144026464598868044) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969646010416) (lf 113261912113206) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1144036915530023070) (lf 1022435873675477028) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195149) (lf 8191291208715307974694) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 8191327250706466537534) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 963870386419318838) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 1080963973643927606) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 7969714093854136991758) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 1294343) (lf 5435957261) (lf 5435957261)) (node (lf 7583703081) (lf 113261241024556) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579089) (lf 1035940072535146572) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 6936804516513626652694) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 14362386518) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 1080963973643681838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311374549144) (lf 1144039658134372452) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056411) (lf 7969849211738563002400) (lf 2056411) (lf 2056411))) (node (node (lf 8191210140627843104910) (lf 9060679764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943860034904068) (lf 126456320278586) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876195) (lf 1044959920737026108) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 8560136023695180660784) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 1153040263674527792) (lf 286731)) (node (lf 10773096719422698307588) (lf 125353386246244) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393151171) (lf 131955220676686) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 140751447810128) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2885804043) (lf 3391851) (lf 1153049061915164752) (lf 2885804043)) (node (lf 33538124898341) (lf 1135019266887614540) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027697804) (lf 8043708259921224646714) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 8560226076996030562318) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 94566925844524) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 918828890037256236) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 1135020364117508174) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 1153009475872096282) (lf 2023651) (lf 2023651))) (node (node (lf 14698111115) (lf 100064618512438) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 1035941170838618158) (lf 4228341807) (lf 4228341807)) (node (lf 696397) (lf 1022405086275698708) (lf 696397) (lf 696397)) (node (lf 141304358887615) (lf 8560081973902582349860) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3178809) (lf 1153030368606601272) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 837764099294576684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 125358956118106) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 8191075021639542636556) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 981902377114878038) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 9298140900131284402234) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 1153018271562596372) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 100064618266670) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1135032458745249876) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 6494001599448057430048) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971266199692) (lf 1135009369739460666) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044446) (lf 119854821228590) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612375) (lf 1022408385615937568) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260675) (lf 6936804525309719674918) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3342661) (lf 8191291220809935880252) (lf 188423)) (node (lf 7046766631) (lf 14362591318) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 139654083887216) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 1153030365653811212) (lf 909421) (lf 909421))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994319) (lf 918828887084220460) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965263) (lf 1135019264605585484) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510795824) (lf 6493974572352735019030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 139647037456430) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 14362001454) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973401685) (lf 1135024762164019286) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 7674674284960909033504) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014032031895) (lf 1035941173053407310) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 778273) (lf 1022424879364341808) (lf 778273) (lf 778273)) (node (lf 3326221) (lf 1153043561538371622) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3490135) (lf 1153030369411907652) (lf 1646727)) (node (lf 15637881001) (lf 100066162311222) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921925) (lf 8486466144289054965814) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958059) (lf 6936723447322287325198) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 112160790323276) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 125355869110316) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360086160) (lf 9372081008709192351820) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8892402629997261095088) (lf 1153024868766679062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416458905) (lf 14630838362) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 918836583665713198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087579) (lf 9372081028500401651824) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719037) (lf 8560172043696106668064) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270361) (lf 1026938371845161046) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 139650460008506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 140754334236734) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 8191210149419573297200) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 7010609525898806263864) (lf 548899)) (node (lf 125905692565667) (lf 1080990363466727526) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 14630469716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 140752723837016) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 981897979068366926) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139599) (lf 963872580610719802) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177901) (lf 1153043559927758862) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 8486430109994477797420) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 117655797940308) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 7969822186842263846938) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 1035927978913873974) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 119852807913518) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1044959918052671508) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 1153024869706203172) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 8191327247407931654200) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 100066161770542) (lf 100616656707747) (lf 100616656707747)) (node (lf 13490512069) (lf 138553095848026) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 7010555458514021908492) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11611021453) (lf 3187075) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577741) (lf 1144031963700510806) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 9372026955618059157562) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 7231970434992514236436) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171548823) (lf 113258757996590) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 9298140892434703007788) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1144040757645852756) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 6789194540624220913696) (lf 8121147479) (lf 8121147479))) (node (node (lf 103364831641740) (lf 963882479369502796) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228358177) (lf 1144040757645852718) (lf 4228358177) (lf 4228358177)) (node (lf 140202699612319) (lf 1022425977802244128) (lf 140202699612319) (lf 140202699612319)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3260743) (lf 1153043563014766652) (lf 1237127)) (node (lf 3825606697) (lf 16107421808) (lf 3825606697) (lf 3825606697)) (node (lf 5302214667) (lf 9371783759039157452854) (lf 5302214667) (lf 5302214667)) (node (lf 909411) (lf 1153043559793541132) (lf 909411) (lf 909411))) (node (node (lf 927828394321764486) (lf 100064618266629) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 91277957943850287122169870) (lf 981879282806931500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 8412697194487219961932) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363537) (lf 8560009908611962896406) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410069) (lf 12483354682) (lf 3825410069) (lf 3825410069)) (node (lf 101717040758936) (lf 16912449582) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973401625) (lf 9298185953719744233562) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164280) (lf 1153022670414479392) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592731) (lf 1135020364855738446) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624729795) (lf 138550679928886) (lf 13624729795) (lf 13624729795)) (node (lf 729169) (lf 140754334122032) (lf 729169) (lf 729169)) (node (lf 3260687) (lf 7674674293757002055728) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3514795) (lf 8191291226307494019142) (lf 1646725)) (node (lf 3959791659) (lf 927843788423544890) (lf 3959791659) (lf 3959791659)) (node (lf 59928820162629) (lf 8855419040162426601526) (lf 59928820162629) (lf 59928820162629)) (node (lf 1663147) (lf 7010555459613533536270) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 117658348478550) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011216) (lf 139649520484396) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107619411) (lf 113257751412814) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 1153029266813255702) (lf 974965) (lf 974965))) (node (node (lf 50031738707979) (lf 15436144742) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 1080966172666970158) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 1044959917515800588) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606975676) (lf 7969930276531855818784) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88521290481808) (lf 117656670634070) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 119860458373196) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1022439174357893188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 8191237171017337569328) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1153024871048380472) (lf 1335429)) (node (lf 1026915284114751620) (lf 1135039056553410672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 983124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 140753059471464) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 1144027565653999694) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 1135009369000935482) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484301) (lf 6493974571253223391252) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 1035922481355735084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1080958476085788716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 1035947767908483156) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 1153025968546758682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094669) (lf 1144014369970962486) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672815) (lf 138546787287086) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376054863) (lf 1044959918186889238) (lf 6376054863) (lf 6376054863)) (node (lf 141304359002353) (lf 1153040262869221412) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 303109) (lf 3408193) (lf 1153049060304551992) (lf 303109)) (node (lf 1035920284480454790) (lf 117658348077102) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 15301804132) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 8191147079233580695564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1035953269224816740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 8486430127586663841868) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 1153029266679037972) (lf 16175194319) (lf 16175194319))) (node (node (lf 118209782145171) (lf 119855693643822) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 9298194935630231552044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 139646433427540) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7305703374689027883040) (lf 8523800631) (lf 8523800631))) (node (node (lf 122606352326811) (lf 1035940073541779532) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094107697) (lf 139646433427502) (lf 4094107697) (lf 4094107697)) (node (lf 140202699514015) (lf 1044959918857977888) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260681) (lf 7674701309857208188966) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3178833) (lf 8191246185913173721150) (lf 335889)) (node (lf 11879653543) (lf 837769596852715574) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 918834387595395126) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1153003977508569102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 94568604295212) (lf 3288473615) (lf 3288473615)) (node (lf 3288719401) (lf 1144008871808188460) (lf 3288719401) (lf 3288719401)) (node (lf 114912858316945) (lf 9298140910026889052236) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419347153) (lf 1153012774138593302) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5973155865) (lf 688133) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 100061195714606) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901657) (lf 1135026961187274842) (lf 8120901657) (lf 8120901657)) (node (lf 1007707) (lf 8191201133424225517600) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592719) (lf 119855827861588) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042054213) (lf 12482936890) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585318751787155488) (lf 140752723574840) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3227925) (lf 1153022671488221232) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3408231) (lf 1153040265150922822) (lf 1384601)) (node (lf 90067113590792198824411146) (lf 1080966175754420282) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 8855473083357955145782) (lf 5167947789) (lf 5167947789)) (node (lf 8389533805) (lf 8560081961807954444302) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 126454441500774) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 7527109346167288709164) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8486466157483194499150) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1153035863883120662) (lf 974899) (lf 974899))) (node (node (lf 1270064576834265098) (lf 983047) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8389107757) (lf 927853678659469358) (lf 8389107757) (lf 8389107757)) (node (lf 1126020317460381850) (lf 1022421578547707918) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529118) (lf 8191327234213792120864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11208532131) (lf 1080983766396960858) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 13691191372) (lf 56630151012419) (lf 56630151012419)) (node (lf 130307497435301) (lf 1022435875957178438) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 8191246178216592326704) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 1153035865627951152) (lf 155655)) (node (lf 12013887651) (lf 1144034161180262490) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 119860592590926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1022435876628267088) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3211625) (lf 1153040265822011472) (lf 1006739467)) (node (lf 12550758539) (lf 981896879556739148) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 918836586618650682) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315693613) (lf 1153025967741452302) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 138549069406332) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 837764096744439852) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 9371927887421373104206) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 6493974574551758274586) (lf 2007267) (lf 2007267))) (node (node (lf 12550627475) (lf 17046757502) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198956) (lf 1144026463994478638) (lf 138551150198956) (lf 138551150198956)) (node (lf 6107603021) (lf 140752723230734) (lf 6107603021) (lf 6107603021)) (node (lf 141304358953183) (lf 1153049058693939232) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597575) (lf 3424567) (lf 1153025970560024632) (lf 1597575)) (node (lf 30239724199971) (lf 1144052852877934716) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028807) (lf 14362280022) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 1153006176397639692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 10604183636) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945543) (lf 9298122885732774887482) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523751535) (lf 7231862348601457147924) (lf 8523751535) (lf 8523751535))) (node (node (lf 83572884127876) (lf 1144008872412823596) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015777091735) (lf 8855401020266358947884) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653084887) (lf 1035953265466703956) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566565) (lf 1153043560733065242) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894349) (lf 1026922978682372154) (lf 12684894349) (lf 12684894349)) (node (lf 105015844192414) (lf 1135024762163740718) (lf 105015844192414) (lf 105015844192414)) (node (lf 69825364451407) (lf 1022435873004388378) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 7674638259462424887334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3178821) (lf 1153029269363392572) (lf 1613957)) (node (lf 2751782949) (lf 13691502668) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 139653412798566) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 1153024868095590412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8707709976289488437388) (lf 138549069316216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1035940071327039564) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 1153049057888632852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551489900678) (lf 8053440519) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639543) (lf 12482723886) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 1035945570093285462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1153018272367902752) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606352326799) (lf 113258758045774) (lf 122606352326799) (lf 122606352326799)) (node (lf 1441185969646010400) (lf 12214501430) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1144036915261587614) (lf 1044959919126413348) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244301) (lf 1153035864956862502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3359063) (lf 1153040264614051902) (lf 1187975)) (node (lf 15637749925) (lf 981884784928833590) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 100063611879478) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 8191075022739054264334) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 1294471) (lf 3288604689) (lf 3288604689)) (node (lf 7583703057) (lf 11543412780) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823360118984) (lf 9298194953222417596492) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419117745) (lf 7674674279463350894614) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780629) (lf 14630469637) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 100063611633710) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374549144) (lf 9298240003512342544486) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 8191210140623480274976) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140627843072142) (lf 138547525812308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840311491) (lf 131953878499386) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 140752723607612) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 1153024870511509552) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 8560289146082511536176) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1135032459483644004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 13825409102) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 140752723771472) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3457387) (lf 1153043564893814872) (lf 9597722763)) (node (lf 33538393350181) (lf 1144026466142371916) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062962225558880396) (lf 8412643141396086767674) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 1153035863346249742) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 94567060062252) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9298077842039919706156) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1144027563506466894) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023635) (lf 8191147086930162090010) (lf 2023635) (lf 2023635))) (node (node (lf 14698373275) (lf 963870384875814966) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 113257751363630) (lf 8523341883) (lf 8523341883)) (node (lf 1024085) (lf 1022420479438716948) (lf 1024085) (lf 1024085)) (node (lf 141304358756543) (lf 1153018272636338212) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7969930289725995352120) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1080958479173025836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 126458467762266) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 8560009903114404757516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11610988683) (lf 3449251) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 1080981568917209174) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 9371927876426256826426) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 7231952420594004721684) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546404981246148614) (lf 102263641554990) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 8486484153190006341676) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 1080990361923141716) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 7674593220167616217120) (lf 2023543) (lf 2023543))) (node (node (lf 103364831690900) (lf 1144016568994218042) (lf 103364831690900) (lf 103364831690900)) (node (lf 139650796011678) (lf 1135026961187029038) (lf 139650796011678) (lf 139650796011678)) (node (lf 122610245099679) (lf 1022413883174158368) (lf 122610245099679) (lf 122610245099679)) (node (lf 3416479) (lf 7010591501604692099110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3162439) (lf 1153035866433257532) (lf 319495)) (node (lf 3288670245) (lf 14631026778) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 16912449656) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1153035863212032012) (lf 893027) (lf 893027))) (node (node (lf 711647915559436422) (lf 3506559) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 25841409253391) (lf 927836086473179180) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 1144026463994544204) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488242360368) (lf 7674566193072293806102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 12214902838) (lf 3825410071) (lf 3825410071)) (node (lf 101717040758936) (lf 14630469678) (lf 101717040758936) (lf 101717040758936)) (node (lf 66526426882133) (lf 1144031961552978006) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 7969822190140798730272) (lf 16577650871) (lf 16577650871))) (node (node (lf 122606218076311) (lf 1080977169192976462) (lf 122606218076311) (lf 122606218076311)) (node (lf 13356277955) (lf 126456051843126) (lf 13356277955) (lf 13356277955)) (node (lf 6376071249) (lf 1022439173015715888) (lf 6376071249) (lf 6376071249)) (node (lf 3162383) (lf 1153049059096592422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1153035866970128452) (lf 1187973)) (node (lf 8560118009301034123428) (lf 1135007172259708982) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388921869) (lf 963870383869182006) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 7305658328797149446158) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 112160790339660) (lf 10805715087) (lf 10805715087)) (node (lf 97318323159184) (lf 131952938975276) (lf 97318323159184) (lf 97318323159184)) (node (lf 1080978823225868432) (lf 963883575726997582) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107209818288) (lf 7674701301061115166742) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563942553) (lf 15301640197) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 102260219002926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107521051) (lf 1022424876948422668) (lf 6107521051) (lf 6107521051)) (node (lf 141304224653501) (lf 1153029267484344352) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270353) (lf 1035945571099918422) (lf 270353) (lf 270353)) (node (lf 1026930679425286276) (lf 113263388508236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 8560145030894435418160) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 7674692312553558081592) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 126452763656294) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486430125394151096454) (lf 15301640276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 1044959923018727518) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 1080977170870698062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784583) (lf 981886979388637242) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 1153049057485979662) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 927836090298646572) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 963864884029325356) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1135024762163740756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 1153022670011826202) (lf 1859795) (lf 1859795))) (node (node (lf 10805797013) (lf 1080963975187660854) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148527) (lf 126450682986542) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 1022405086409916438) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 1153025969217847332) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3522875) (lf 8560262128882793775160) (lf 1089541)) (node (lf 127005875314855) (lf 102265185058862) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 139652607492186) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 7231916387398939181068) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3219847) (lf 13758505101) (lf 13758505101)) (node (lf 103915460010125) (lf 1080983767940464730) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 1135009369001230394) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 7969840197942238478356) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782161559) (lf 9060384814) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 9371927868729675431980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 131949449314388) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 6936768493214165762080) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521357615255) (lf 963882479503720524) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 1135039055815114798) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579599) (lf 1022431475360464928) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3342663) (lf 1153049060572987452) (lf 1368199)) (node (lf 7046832169) (lf 1294456) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 7600977392753112088630) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 1153049057351761932) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 125353386082309) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1080958476085477420) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 8486484170782192386124) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363505) (lf 1153009475603660822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893717) (lf 13691297868) (lf 5972893717) (lf 5972893717)) (node (lf 101717040758936) (lf 17046683694) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385289) (lf 1035947769116541018) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466033208) (lf 7010609512704666730528) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014031999119) (lf 1144027564110495822) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 139650191573046) (lf 14161600707) (lf 14161600707)) (node (lf 729121) (lf 1022424879901212728) (lf 729121) (lf 729121)) (node (lf 3326223) (lf 7969822198936891752496) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253521) (lf 3391845) (lf 8560226107782356140102) (lf 1253521)) (node (lf 3959808043) (lf 102265185271866) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 981884782378696758) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 7674638246268285353998) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 119857371717722) (lf 11879456909) (lf 11879456909)) (node (lf 131953274978448) (lf 7527091331768779194412) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698602707) (lf 1135020364117213262) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 8191246163922941165590) (lf 958563) (lf 958563))) (node (node (lf 1270046982567772170) (lf 16107217008) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094124077) (lf 102262634922030) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868874) (lf 140752723214348) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606910140) (lf 8191291205416773091360) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1335331) (lf 117656804851798) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 125358016593996) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 1044959921273897028) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277083) (lf 1153029268558086192) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 7305766438277950718008) (lf 1597573)) (node (lf 1026915284316102788) (lf 1144046255673950320) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 16912449620) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1152999579327774732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292645) (lf 117658348077140) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 1144016568389894202) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 7674566191972782178324) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 1080958477629521964) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 94566053740588) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038389123694614) (lf 1080983764853276756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 1153029267081691162) (lf 2007157) (lf 2007157))) (node (node (lf 12684845205) (lf 927843786880041018) (lf 12684845205) (lf 12684845205)) (node (lf 105015911309471) (lf 139646433132590) (lf 105015911309471) (lf 105015911309471)) (node (lf 8523604055) (lf 1022405086678351898) (lf 8523604055) (lf 8523604055)) (node (lf 17249059068) (lf 1153049058962374692) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 565253) (lf 3440961) (lf 7674701321951836094524) (lf 565253)) (node (lf 8486322021408760414342) (lf 131951999451182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 138553766936676) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388457) (lf 8560081960708442816524) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 125354929750116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 927853681478058060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 1153030366190682132) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 119855827861550) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 9298239971626505338924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1144052852273938516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 7674638256163890004000) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521357582479) (lf 1080976069815566412) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094107681) (lf 1144052852273938478) (lf 4094107681) (lf 4094107681)) (node (lf 1144036915530088654) (lf 140752723378208) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293449) (lf 8191210143922015158310) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3211601) (lf 1153030369009254462) (lf 598033)) (node (lf 12416524455) (lf 918834390145531958) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 9298077847537477845046) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 1153006176531857422) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 10604306478) (lf 5435957263) (lf 5435957263)) (node (lf 7583703087) (lf 100067101294636) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595529) (lf 9371927886321861476428) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 7010555464011580047382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 1089620) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 963870381587218478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564376776) (lf 1144034160576233562) (lf 14564376776) (lf 14564376776)) (node (lf 1007675) (lf 8560136014899087638560) (lf 1007675) (lf 1007675))) (node (node (lf 7010483411371519295630) (lf 125353386082388) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042086981) (lf 117660227125306) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1022424880169648188) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 7674692308155511570480) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646745) (lf 3424615) (lf 1153043563685855302) (lf 1646745)) (node (lf 11611234467) (lf 1135009371282964538) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 9298194941127789690934) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 1153018271159943182) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 131951999639664) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 837764094328520748) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 963883578008715342) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8191327228716233981974) (lf 811059) (lf 811059))) (node (node (lf 10671579283) (lf 1106040) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 981896874993221678) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1022424877082640398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529086) (lf 8560262115688654241824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 119855693889626) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 138552156323916) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 1022439174492110918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 1153030368069730352) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p32262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc19e51d982de475e07d8082a3ab03f404151d38f8a22dc3f351d18b0a346a8e7c7fb0f711ef63de812311221f7a430c7bb114e21828e6c2ed0105472e13482ee8ffb229c3fe51c98ec6471e3b383aca38b03cc04150a3a1460f128e1c171010547060a7815d0a3546fe27b83d70829446e230911aa37b1d9436184610f361c3c2bb51af8eca15ec2bc866b235d46ee8cf857d0cee13fc27e8283237309fc01a51b781fa07d403f84eca36b060c857c37f215d46c6185830922a946b63b187450d7e1e528d4c75f073221ca8d1c27504f208328a6c0fb03e921a64578868a247163460e485b90ea216a41bc845106d23168d18bfc911f110c2a0488190521dfe44d88808cf31d7c1cc91228b27164c8d48c328cbb1d6c3bf86fd06bd164e8d88c5122422fa43ad8679236a13dc6138c1d0e761974627859317fa1a843498af118920dec353914d1172231c462877d0b2a46b452b465da36231448908be90eb619e434b86910d3a1a7c61e8c4917fa2bc42ef86a704ea0e3c1bb82e30efe231446688c711362044447829b08e219728dac6630cca15f40c28a56a36346a461991b114ad46ce86688b8a36316d48d651af8e1e1e6a8d6c6650cc606142bd51ab8ebe0e2c89151a98b0a160c627869d17f9469e1c187670eed46963b387730e160daa895c5e12255468e2c98c1ca3431ce4356877ca33f19bc38b857ca33b0ffc305519b84d20d628ccc4db0979465e1be82d90791465622b8486a32711040415121a242295a8acc767213a0dc484f8309061645628aec6910f451fc645a87f0a21b443403251218ece25fc4bd915d1866064c84e9193213e0e0c8905193a2ba30cc22d9116a13b1d9c33a8285050e42728c8c4470105463e27a851aa31b1854323518b8d261ba28c4c6a70ef9461e447865ca30b1aec3c951838e8e1e4a8c0c7590e761e028abc7670e360c2418591570afd22ee3b385790e360dca3d7c7af117545fe1819134a2fb060c8b751798d4245e28bdc28106fe45e605c82c28f071d6c3c151778d661e0a861c767218545d635d8798a2e722ec45e883c90e71cf43c047b18f6221ca8b8c54d0a3545be3b38303073e0db22b1c5811865157e2af807f0ac545b63b383a30f350bd613582ee85e30bd403c82f08a8f1d3c09f83408a83151c3878540a2d71af433b516988c6117c01a51678eb61ce4356877e8c1f178430751658bce1b04209874b0c41458e22b9140a2c31ca460e488b8f3a1e523dac7b5111619728afc5e70bd608f28aec5811839456e45e886ea2b3119c8abc4650069455622e84590069454e1c0869f057d454617186ca90ff21fc465514f8bd217ac01a514d983a1a7462787290ed5452e2669062a29313dc2d7857ea28f1cec2d4877ca28b22ec45e88948f531ea43e780c2a287428444951418d4243a289fc6a7227b1d6c3bf513b85c61b3289cc5e50e5a1a5c30051378bca1a6c87451358e9e04fc19d513381720b02889d1131189207e38d85488f671ecc40f5131877a0c6a43fc8af10fd44be13b82d2a25b09cc16d82d286a70d4c32e512b87fe183a894c881113621aa893c78522220b4a892c0b90589448e17e835ea2434464627511f89e6146288ec43f0ad1446e27b85768efb1d6c3be51198b1e307288bcc1d110b16345fe484f909e221288ac4cd0d99444e46388b8903b226c40e5111903a226c466510f8216049a11dc0570475443644887bca2170c1c38e8117067544261e784168c23015c308823ca20f011412d81fd0435441602b825d0475440e194835682fb13dc2bc417b82fa002c0bd410f8222043c38e5101a2023cd412c8f44a203095412b8f52a1ff010c0b48082a1fb07f410b50fb83fa086287cc05704fe08f287bd0e90cee1d940ca50f584ba096c15f50efa1de3db42148f78a1e712c41ea8414a1e3080c14450ef886210b47b550eba1d643b420d8419094e0f3c24350ed886a10dc24350eb89624262874c767050219da873c4570ced439602b825f010515d62ba86768a6f116c33b45318a6e14c438e50e3886e129c27650e180b210ec04150df9f0e1b1c7bd50dd8bce1d8c3a2871ca1b7111437086488ff722dc3fd50d784b6435a86cc16d03e9435e02b81fd047d435602b825d0481213e45a884ea1a71d8434b872d0ee543462228082905f22e43da882f113e0d7c32c87028c9f193c329870306be228c4578832a19f01dc2b050cd918e20ba275c75b05fa1cf41b290b70efd139e273807b09d5426e84d857ea197103401a50c98ec21a7c1c287a30eed431e34f90c58ec20e143bc45ff8bca17fa861c36d06de1c2c3338778a1831fa445387d2a17f1d3c38e50bd8eca116c2be50bb8ec21a7422d87790e1215f285cc8d10792210e3d98842a1671d9427b85ab08c215da858c76509ee16ac230857e90631d6c85987b5117242c441887af11921e043c186f50c9a1daa858c3610df242c285bc8c9216b22f441850b38eb620bc46283610dfa1e02858c3630ca61daa857c28106dd42b618183aea15715643ab50a98eb61ad4139877f111b19744648353917a22321a8c35300fa0d42853c7210d121daa852c2d90d6a0e541e2877f214720ec850c8c71189427e2be871b06e142762be909b89fa13fc01a509987aa107284bc7490f35425603b807d05f1190e13b827515b1190632080810c85) (ReplayFast.packedGroup 6 0x494639685fea49f025c068524d8cca1dc2925c55320f9492607980d4a48f1b0c8c152318d3a1dda8fbc5250acd47be34e8770a3d30fbc24551e5822605028ddc7250ab21d4a8d1c4f70aed46762a98752a30f09ac324512d8d861e4a42cc859225321a428c512784e621c225dc66b097544967e5860920f943f681d8751211d43ae1e78418a14b189c3a9509f8a9e1d4a84dc03923ed341e3b291ba918f1d6c893409b80a6026a45ec5e1225122de3b2909a8ca3011487e464f8ca2193a45ac75b214922be39f919c915b016487548a78ece427a275c39909d522962f09230913f0134683489b8bc247a244cc76323dd224613491e4911700f48d148898d5644b243dc6a1224921de3b1888a90e71d6c43943638ebe0d8a2f8c5df0be1048601d81208c171784305420f807a083a108c03d0421083601e820c87c700fc1f143e1807e0f82054c039015102ae01c80aa814b00e405240a78072029a056c039015904be026812e825b01340964133809a04ca098c04d026104ae026812a8183012c06040c580960312061c04b0185032602580c8818f012c063422d809e08b2117c04f045d08ae027822a8467013c1194125807604921f2c03f07c908c60278230824700ec091440380a2100a202c051080910060288400880f014420347818eb61e02306c5e10c19204e45e881290eb22f443b47bf918e1efa433c8c710f5215646388669047231c41140179122005a404c89110111ffe44887fe8f9322443e447d591221f52429c89110a9212e453884a900f229c40347e9914e1fa23eec8a70fb92116453885290572114415486d90ea21b2438c89b230d219644d889890c722bc456484d915e219241cc8391099215e41c8862909320e442b482190e22222407c8711041202e438880a900321c440047ab916e1eaa401c8b710911fce45b87f28f4f22d43d347c1916a200a381c8a50e051efe44f870284fb203c13e40658f8201923dcc7bf00c91ede3dc80648f5b1edc03240178f5a005a3d5c7ab002d21be46488bd10de15c28bbc75b22ed0d7e3af835e86cb1d7c1b243618ebe0d82853c759214d1e163ad87848ae31d742b845f38bbe17ca2fac5df0be948be02c922e89c31a5427051df80aa477a8f9c76323e547c62f391f0a433136c90c52138d26484a8bdc6a122f546fe02c91bea15f1d9c857511b8eca446a8dac767236945d63b19174a30b1d8c8c251bd8b6246f28c1c7632305184612e8610a48b096c11d510f8086443a884c0592211454e1409152a28f1acc8a351498eca45220bec76502f943ce02c90f2a1f7096c87d50db84da436a11ec057047908fe02b823e8487015c121441980b2106220ec0590839105e02c8416882b016420a441b80b2106a84cc05921311e5e3b187968f2b1d8c3ca47998ec61e623c9c7630f251e6e3b1879aa12f1d8c84b424180ae090210cc045043115ee3b2857a8af31d942bc43738ece0dca2bfc7650afd15de3b285768afb1d942be47758ec21dd2104c5eb04110f662f483d881a7014c06946218bce18820a1c0550285051602a8144828f01540a340d580a60352067c053019d034602980d08177010405d41278086049a0a0c055028118062f286008c3f179c30f461d8bce187230dc5e70c3518662f38618842f011410b421f808a087a10dc04504350876022821c87db011c1f643eb808e0faa1f8c04707e10fbe02383ee87e7011c1f9436b8ece0daa1b6c76706d90dbe3b3836e86e31d9c1b846038bca180a302c5e50c091de63b087788eef1d843bb47738ec21dca3b8c7610ee1485e0229216a33f1d948cf515f80ae457a719c293051e38ca3d3c7a7002d490e1e18f868137033c04c809b0ced4906314834720792ede809900d0ea23f7259fcb3f05be0b8c56d4b3f976e0b6459f523f883217a41eb871ca47b1c7408e9238a47713e427d8034a47319c433780a1229d48de19c81db067948d67b0901d07863f9a919c1b5035e024405d52318d5a1832917c3d5082d48b6181839f0a8d48ae02c854089c30bb42705229a0760f0c7c252279d0e0b2c7e052258b42167c68052238d6a1ab45d9522185020dfc0cc82c2a43f16842cd8d04a43b118c06680a0a43705c41a752198d7a115c25f521780d6009410d521580aa015c1a052138d7a136c37744e18d7a138437752118bc21ac43a082290c19483e39386830ed71d643b548179136205a906c2810589482e3f88176a41309dc8d55207854219da902c22105ae0b4a901c6b90dd548062d2877ca3ff148438e51fd861a1c728fdc27506ee46aa8f5c2d923d547e640e8834914722bc27888a29033231c40c4d239a4601928fbc0651a4602b28fac06f00e60bba8f9c6bb0f2947c635c861aa3df16ec8c251eda19a20ea8f5c27305a521e644d88788f53012c3d451e98d5a182a3ddc8a70f760192430c86100c9473e03291cf0419479e292852d03cd1f9645a87e4a3cb05b48eb48a1917a228438151e38a2a27223dec7bd00c94786165851512751f6e45b87da9a8b01940528d238f8a1ee2683c1030259340e2cb85990b36340a66eccdd1a8a16746834cdd8b3e168467d4ccd99ba16042c18ccc99bb33742c68d22a3bf05940a04bbf871e2efa413c8af104d477645788a391461c0a3e7c8b50f9d44a639f85192252182a5dfc38d177d1f1645b87c4a3b7)) (q (ReplayFast.packedGroup 6 0x4ca62c785851a390ca61948789075132c639888b498ff32c463f8d3323561cdc3929328a63b4c741a8440f8d7a136c22b83690d2612e419286ed0876103a994d29f0ea91cae395872318394c6639a85530b2e1462595d31906f22caa98ccca706fa2c0298bd0512096174c7ad51e98c9a44f28e4c5972011471e3df88a8a2071bf41af43258d7a136c22b8369097e12e496e86930dc609a40789311115a19dc881827f09160c9499491050f12186c99643258d7a136c22b84bf01e212e43498329064a47a487548ad8ec21d8c3cf4369a5ba1a4c26d86bd238e1bb41b481dd23910da626d86bd08ae12f426d86bd0d26471c37682690f1e4b7422b8369064a4c5c1ab432586520c948f8436984d21e3c22b879f0ec219dc98c836911594c6603d843505de0a8c245531780ee4ca2456c457115a121c20683eea38f115c34984db0d7a09b48e384bd08764c5c26d84570d7a471c25e843b0d26103e207863726314cde083812aa63f037406d8f3ea62b05a41ac53138116030a985c0e901be3982753c03b007e00f475351c783ba1e3c96e84db0d26115c35e91c6a5bb115c34984db0bce179499b870d0bce17ac26d869308ae4c3435e86ed04d24b7498580532622077406681d709724c8c8759312a6171af426d86930dda4b742f3870d08ae12f4876930aa5bb4b7438382690bce115c98f84bf0f1e1e7c38c933900b21c343899315247d4ce622b90eca63f1c3438985e708ae12d407891e9019e43ac047848aa5bb09a422b84bd097203c4988878f075a49cc96e4d5f89b61a4c22b86bd0c0e357c25e84b90f1e077498f85e50e3219c499b86ed04d203c498883ad24e60dc41c0879e9b9737f46e586091c214cde13686470882121a98fc4db08ae1af46af84bd097207743c78693238f471c98f53358a0a048a98fc1dd0cee026499a51c981e2472404d531786d2191a881c269263d357e30384570d26136c35e91030dda09b421d86470bca0da425f8d5f0ec619dc04c9316a66b033c076848ca6670c9c0b18356a6634cc45a18379160d4cc61be8377196d4c5e1a88359074a01dc0674d5f87120fd426d86bd0d26440c37686230756115c303843b04da191c2f2834306a20ca418f879f0ec21cb498b871d09ee4cc46af87330eaa22c43bf860b0d622d5a6afcd5f0b0234f2998cc510e4a3082991d23b0a854c7604c839f019e4c6e03b835887571ce48b3887f11350da62f284570f1e1e7c3b0872d0cee4c6c98b85b90a620da41d5531b8ec20c7c2989316a207181c26d869308ae4c3435e86e304d24c8c03d807701e203dc1ab9103097e122c18f878f21d60f3c3cf931b0ec24c741f753238dc6181c34984db0d7a4cb4991532f84ee0b52996c26908ae1d8c3c78789097e4c448f490eb09160a8c0478677019e4c2c1d2932180fe0d5a875c43521d547a6134805908ae4c3420684090106058c2a187090e361c5c98e932123d14cae43188caa6474c8c1a85329875243a4177532783f20832992c2ad04314c8e18f879f0c0e09a426d869308ae1af41ac807f262e103498d9314a64314c433b84bf263f0a8c988531d80b2179430085310cee1c740ff84bf013248ea98ac40d0ec2115c24684870ef20ac498884bf262a14c298dc72d26330fbc2435317a1d6121a98ac5e507dd4c4e05c848aa62303c41774b2b86ee2caa987c37d06f22b82986c0470082122a985c5e90e2e10642dc84bf03ae150a984d06720720edc80652f185024bc4983c70b06e14c1627987bea6071b0411c8620a603048497fc7db0fcd4bf63338370a5f7094c88652f986060e841b652f78f921f7a97ac07705ed4bce39887809a934bcc68985591a914bce2a9854d1a6d4bc634f83810ee54bbe0898142a5db0a041bf836aa5d71a7c3b948c78d6a231a974c20b0be54b9e360874b08261862972c4470c954b8e182823ca5c3038405652df97f6132460652dd86fe0a0435090e90e320dc296dc3470ead4b668b48676a5af1d2c38e52998d824a6296ac74b0c414b4e2a7851aa5a3057c0a0521184520b4a440c74104524844440831aa59f10c443051278d6e449a966c28706dd4b2e311861aa593218c3ab52c78f761f4a962c081258701f42b452c184523f028b8c4f322e14afe33a82c2a57b0bf41b052bb82ca051a95cc4570b814ade12f8240a56b188c30052b382de15a403d81f4a5630b641e252af82da0d5a956c07709dd49961bf9264a55705840a052a9831e4562953c45b25294a960c790bca5470ddc13a8362a543063c861529f90c620ca94ec28106d54a6e35080b90921218643084d6a1870e0c8615299882612e21e9c3d307d54a5e3a286bf0f254a5635080b909194a4e345837d0ed54a46311928f87ea1862889d1130ed54a361008216a5170f3c20a52898d7e1d14310861904c2192a943cf7b1ee61264735528590a2200c1f1528384c208ea940c169069d49fe1f0883900c949f634b872d0ee149ee04d84bca4f322bc3a9927790ce22a293acf811ee6145476b43e98d320fa42ff52518d2e4942939c097019d49c63d788aaa4df058c0a0526d82e2159a935c1710ad149a61368644a4cf1c8c3138754a4cb0a041b8526384d20d3a930c7b9101608aa92fcf871f021d447aa525da452404292dc55f211d496612c824b1149495e3d587d0a4ab04bc929c7e50f59) (ReplayFast.packedGroup 6 0x156e07e86c50ab613bc5958457211e24e403e816d02c209045af90391e023f2c2cb831716c228d40dd857e927311ac24981f5037607148658f251d2644cc045931301721f4472987c50155156e07e807f010210dc22181f506ae41f484781c116be145c780455581fa1b142aa84ef00fe0204222835719f9155607e86c509b2115c2aa86490c8201f4133869903ea18140e290eb0985155623580fd21fa01f40fa81bb219615545d18ba512722b4c2ad855d0c5202e484d8e568aab11ac2a985550aa2251c56c8bad213602e42cb8e54a1fb4abc67ecb5f0aa615345cd4b5f96be2e8c9208ba4976f03f45db8cfd09dd2ede03f8081088a10dc221835704820bdc8098fff201a2edc7d590110c1214446a34cfd89b2115c67e82f122821a8405c83a7038a130c875848e99fb2cac9a590108fc720e43f14b2b82de159a447c0fd09a61b14273936909da01fc221843d16561e5c3cc8749159e0d5c9b3888f19fa3fc47f383b11fb933f616f82e315b22b4c2a99308965703f436284ed00fe110c21b8445236e4da427384d3252e0e8c0dd81c503820e949b3824119fa0b7c59587930e1e42f41ab936d2126423c781907f21fa14545d2536da6da165c2ce8b8aa6db2e842cc8b8899fb404c7ff900d1cfe40447d586090a22127c67e4b2b8d8a139c07e84ed087a2b3c9b3888f0cd6197c22184370eee15ec595913305c64d2e2e4900ca29319ac32f848e965741548478f0320fe1454595513395a6165c56a4acf8cd6197c0d3848e911f19ac32f80b9091d134e36292470e8e1e5c89984d3236e03f40e084ed086e223a269d13309a60b8c17382df05ae460c335866d0cbe1d1c3cb92472696422c9b68acf0b3228a456a81bb22914db6845936d0b324dc41618e4f033606947908ec1020a4cb29b8c1a7017206643bb857b175e16445bf536da6da0b0c05c8b7d0eee16445c8536d870a2e4494a859116f94d2e26982e305be460c3359247099a133c567929516f944ce26991830cda197c923934b26e244cc9b6826d0b9a4dd684593738d8e424a899c2e305be0b5c7bd90df099a133c1338acf22662df29b8d34b09a64a5c36293711ef63e1486f85cf1f02111c3245371a69617342ec908aa6db0f0c81985d324514d2e26982e305ce0b7c3a38797248e1b14273846b26d24d2c9b684ed01e603e47358e31010e02a43e187cf01814db67c28445086e110c7c3853f1f02150427b93331eaa1d445d68599171d4da6040807909d94d2e26983c3248e1b1427382e305ce0b7c3a3879718ae13b421b84430a824ccc9148cbd8ba240e262bc0f9197a315c043881e997b03cc2e68e9498af03e423580c10fa21f14056881f8b9a3952269c7470f2e491c36284d309ce4d9c235901126d2403422184ed01ae03cc07c8e7f1c82021c05387c30f9e4db406044d38e8e1e5c28686c509a64dc440f80d700b6135417b908b1ef601f40fa81bb038a07047908e8f1dfa022c9a5481f8a1a1d1c3cb84d326e2315c36282f10516207c2678f7b01f60bdc03e824504c609740fa8f9b1f8e06ec0e281f9041a3c8474787f90f53022c3d44c578d8a13348458f7b0b3203ec17b807d04d207d481981bb038a07047908e8f1dfa022c0a7933a903f1b149b882f109a6460c3358c57252a207a62bcf850b963dea40fd247252e32f45be87470f2e03ec17b807d04ba07d41d28c570452207c2e58fc6a6e340449a9c5cb200d134e26990110ba6401a269c1ef0d8a0bc4145935305ee0914134825d0b9a134a9b7c4270f75134e14581ef03da422c81d8fcd099e134c1df804f213641541588e54a6a703dc07885cd2116395474a84cd099e021c9a980c2a6db0b7c362936726d2403422184ed01fa4dae2e68f46a6d3152c2e88f47236e03f40e084ed086e15029b3c0ff09da4d9604082f6903f404486a8fcc8a8f1d3c09f881f0a8d4d8e3328675057d4d8624084850ced0cfe128803d009a053c8864337867e1c4419b432981da0ca208cc1190e394d7e25480d2a6bb040c091535b8bf2086a3e5c5fb0c95018e030805f00c6083440087e10f960cb6090800b01490c8e19683230e394d6630a8648a5ef4bdc09153578bf60fba9aac10502454d4e9a180a8a6a3129c29c8414a69f1f9c9a6c7db02454d2e2b6933aa693040c9a3c1230fb21f9444f53458f821fe299cc08726714d0e3e287d0a68301dc27452ff82424bfc096533f8826136c324533d810e031299cc0c326721f4299dc10702f204b43f487f4a6731f14053532d81120294991c179263b1fc43e1530d811e03b4068465da142433432e52dd907a20ec85a90a10cb9464e38c870d0679446e3af86fb10e220d4466865c8df71bec37f90e1a27a42dc1af50cb88c216cc2bf4d5fa4764c8c29f813b2195356e131821a9a6b099410c4cb181f6436263fc14d2626041c3e987e902592e5e02391928027443403287eb109204bc00984008ecf17ec1f9440f8ece4c3c3b3876106d32fac1bb8af28653023c05d4325915a136c35e8693064a1bb4136933308ae0da425c843b0c46016425f92dd1abe4c341a1867704e20264207931d0652123424380ed21d6438487f80cf2646446c0b681d104fe06bc1ba8c7f0f3a2e5c6ab85811a612e5e6ad85811a6a2e5c6588b1a9ab72ea45978cb11ab531fe1ba83430f3e0e949948c7f1ad1))) (q (q (ReplayFast.packedGroup 6 0x584749804f1ce2014474580551b12361c199833506620cac743910b0e3a14d474183d70a02050c1db81c31cfe1e5c12e80fb128e48fc20e843708c212fc512c6bd05ed251e0278e7100a23a2c30a8e970ea228941ca89468a7b4d4474945358a6a14f438e53b79cfe0f0c74153b584be08fa9a8c04f1ce201447458d891b0e176c2e88e8f1d2a10dc25393510a72106c018803307ae185c38e8331028a01f411d510f82be443a7d1c2d11f454ece12e826b0c3d4c6627a931886d70c24142836aa50718849418618a763181413385fe96fb133c2668b7ca75f1a8416245f18e4617c29d6c0f701fe122a9d5c0f509194ea6077927290431b7c36c86768fc3015402981e88c6b18d441087e0a2af1c6c8ab48b78cea0a1414388b6a5930e4c43983472592232a9d3c26d274b05b41ac53a38e7a44f2873d0e711514e8622d8576a6ef1e749bb539f84ca087a9cec1650ad14e6e3ea87f68de7444c3be46f18de6197c37848af8bc222ba9ccc71b0ae642741b953978d8616f48b65271a4e21d4a9cac02f04754e4e2d6879aa7233cfc7b183b71e9949e635485e10c5249e28abc57f08ce455a9c7c4f70a7d4e36209874b0a7d480639d9200a717113425053898c5a1d4a9c3c8cb10c61d4a9c2c83711a244f29c1c79d0ee54ba613182eea4ef4ba43a9460b8ea649dc3055381a27a195c1af537f90c6225a9bec2e305314dee181836aa2a31a048a853798c6e1ae437453778d76460a9bad32b22794dc61f98ff6a6db11041f9535f8d4e0e3c88d534b871e09d487051ed868e0e2c8fd91ed07894c86353867f099e1b22984c74d0e394bd613683569c331a9c398862d1c3244f28a1d143119921d643a88948be318b42f852e990ea22aa96ac87925d149060b7919181fa07d28c3d0a12279450e43286caa1cf42843be4f7383064992799c4f7217938668a186c8966b050c1d2814496332cd458c858516412cd62c0858f1669351e168822a99fb045c08a871c997b10043ebc8490fad315e015935e98ab06fc06744918cbe19ac2454489892219942444b8f86120a141b84b8d88420f343f1c1230fc60f82369c26d0da52d9e00280a696c7058c12f8b5f86560d52406c609045a101c424880c911f0fbc1f5869921cd203e2af856900fa4b5432447ef8cce19d424646d3804a00740b891908c5f111427786db0da619da26ac68f0c8d130642487ee897712ec26044d38d7e1e6a174c7b9101e0ba2172c395071a0e4462a42a185ca0a84269807f0102135480883592451156e2ed908e89ab134c040807b0d8a0bda269c2e505423e1426992970d8a135484585db211e156c2b3937500fa01dc67e44d585ca0a847c281ef03da134c94b86c5111e404486780ff230e11ac2769093225a1d2486a8fcd05ee01f42b3908f086618bc126804f1c321b1484d84d51ca9223e17282a11f0a07bc16f82e32452223c3a48350947b0f8451dc8390f99156e6a386488543134c15082df147617342ad82e5252e1b1451e856700fa05c40b282410c923d5476b8f331f0e0c5c5b3862916c528f62e48f8094771d248968797074a28ea447c6c5225a13b462b84e68ab70a8417284d30ab6223c2e985d10abe421a51dca3b0b3a28f2447cf7b21be173c2238f808ab7156c21b84450886020403f82a105be0b942698b5f111e1d241ab8b8d078632f25c6cf810a223dca447c44508864a5c8968b8d111e2e3a8a0c08126412d7e94b8b8916be44b22adc445010201fc15082df09a64a5c2ce8a3d16be1e5c1d2855a96bf020403f87490ab70d5c5af42a185ca1b1415084cd22820a8424984d3252e1b1420d855b09da03fc0798fff093e39fa2adc2a1099a0b942e68f7a85430b9426986c5054211ac26791410ab63dec80385d1210e43f42b0455ba19e156a8a0c07b01020bdc7a390070ba2110c80650cf81fe13ba2adcf47200e174427790cf20190a8617284d30d8a0a842e6855aa24b4494848513381f213b22adcf4701ee156c7bd85cf1f020bdc6bbc0811a8f01f42b0455b9b7e135607b876305e20bdc9b382a301021b0c9b084ee85430b9426992970d8a0a8406b81ef09aa3d1c7188f7b01b239ac17b9367010201f4135825d04d212a42b38f871e663d547b9855b1f010a8617286c51a8e0a842e68e311aee39aa87ec07d25e9432e0958fcb802208aa6bbc08701861f443e280a90c5f0a2c17842a185ca1d8c36280f105e20bdc134862f1c8a38c46bb83bf0ba6391c72782b305424d9c25286c30ced18be07886c505ee0974131824505e20a2c17280ad0f8e18bc7958f330ffa4c9a317c0f10d8a0bdc03e808109a607b42e985d10c5e4d9c2b090868c5f00e407892970d8a44b43a490d505e20bdc145808100fa09141358263015a159c7ce87c71f9642440fc87fd009e083c31787ba9a8f0b942698f470ba2157c8064bb78fc6048a2adc5110ea218246a342e585ca432c2ad8bb6a197134c2af4e57830a15e25dbc2e509a61b145db8b2b00f60204223937519fb0bdc8084bb785ca2e8a2adc5cb0ab52e8e84585d5211d24e621d841a911f154c31490908ab7172484345558cbe19ac24642e589a64a5c44786c3225a1e64382870f0e1a1d2417242e785ce15642a98b1685cf2c7c2a68b2885cb03f43628bb705be0b9417382e30aaa156c222864909de2cac03e8939211d) (ReplayFast.packedGroup 6 0x49caa7fc66d0cea130aa7ec47d267153ee1659424a9f3197c33682bea9ef081c14454f58a42157a868c26b21a1027604f809d0ced53ce07e84eea9e303fc17954ef81e613a2a76c6bd08ae1a4c33b51d582c247528f6c37723d953ae93290e929d3062c0c3914ea9cf03c404d5145a28a1b32a72c437082d52669898107293125f634b897ca9c74bb434f870b0ef15386077924ea9bf13dc2d68576a9bb1cfc2a79278a9b71a4c13586e5172e121aa6cce912106126483d54d78d721862a6ac57d037a15daa69c3ff0c4e22f28d1c5af234553462da8796a99f05e43f887d8a69f040c9a754cd837607242bd535d82964d72a65c539028553260b183270281531e3e29482a98b1a3c30054c380fa01e40fa411982360462a60c479297f021ca5f54a785a2529aa5fc0d9014d52f634c8600a9770a9c33b54b983f208aaa5bc3cd084216041f054ada6761f9c3e294aca96b1434a1554b38872020aa58c08b28a952be044803901d2053402687ad0f6e1fc43e28179295b160c05354ab88f24ce2a54c43709521052986c4b5038e4c329a3c505268d529e3048230a94b14a42af54a3887205bc8fb54a18112039469194848db71b6c325549f82de15a2163c44728950af615e8667058d52762238568a93714342af5499a18204aaa25c16f28954c26017823b047a0c1c98454978bf6191aa4ac17128dd524e22083eea92310ec20c548f848a0d62a46c3cf086a0faaa45c1c703e9522624184e8a90f10fc2b0548581ca11dc05354838112029aa40c7470b6e510aa3fc26d010550260b780ef03e94d3e0a5934f281151f612f834ea8f71994261547981b211dc24d9338a5df06dc9775477810e036406154758d1e1baaa39c4390829242e3a487969213242c4848082a8e31b0c3cc546f84da0d62a36c4430acd4dbe028936ea8d7006c0118082a8d300640108082a89b073ca26432d8f8a0cb2a33c47d014d519603b807b0ad1518e22180fd09d151861e883ec8c1f228443e860ea8bf01441e6927ea8bb09b4323535582a64d5204ac093012a19daa26c5292899516e221816528b314a42b0535788824d5aa2bc2d10181194612d8650a8ab126406147bd80761ef2a29c03b02ae10bc3de5451879a1824201544f83a249caa26c16525dd512e02080f50105512625284af0ced511e22184eea88b1fdc3e480a6a8871b0c3cd5441874a08eaa1fc7210ed519761c782750cb9491e2db9246999b50fc666858f0b22330aa1fc585199912de2d98576896712cc25b8676a87b0414a1dc509171950e628a812ca86f03e4240809501754d660828120853b01f403f9358852f0a5c329829c8f9711043e554358bf2441aa19c1650a52050aa18c033005e0fbc03f8126a85f00f40a8804d08664bea299c533022e050a8efc11323bd084612381f9042150b625a924ea693052c9a4542b80ee01ec2b2400390a644340018400a85313b427494278d26123a868c0ff21a1509604580c0a847077404d54218e5a086aa0fc5151b3943d687a823ca83b025c8a74c7f81b631faa0ac6712829506e02a80572325297652e8a81071629c252ec38f07262972a0cca45071e296aa0bd0a10f01505616293f50585504e3638db6a82336340ab8db8a18b1a7c38390c49a4f18a4693540f80da01a42b449df8bca179c4f289df0c4e2782a06c1550241502e0a59409820604aaa03c171280b110c2b44ce58c4a33929f7d3ef1bee10a470554038dc61902a00c15b02a6364a9ffc0ed27fb023c06753fb808a010416253f981c24fde04480a4a7eb17942f58d5aa7e705ac2b453f1807e00f46e153ef886210b46f851cf83f2473a9f6c7bb0f6e1f1c196c7db06594fae01d803f1b214fa604780d2a79310e49e453e782e24f9621c8568a7c71fac096531b80f24c6a70cc07f01020d62695c67b1c31331e69586251a6133166658cc70c4e33129f0cc3b0c4e310a9efc0d922194f762f285e704da191c03f8358a47f17942f5923ea7b717bc6d953d9829a04b26cdc051009a366a9ebc509182d4f5606584bea7a71e3c3d153d1a79e4f069e08db8a79f17642eb8e06a79b17942f5826704354f2e2f285e907dd4f262f385e90a4a10629e3d0b506bd4f1621e83eca7870bac13686eaa78317546db518d808646329dfc5ef1a554ef621e83ee9073019441c83e4a77710f407c848309dd4ee66ed83c31ba14d4607c84e8a55f1f043d6523f84ca086a6e9cdbf1bba0f0c6e951d784ba08f28c6c10d0122453a8c2c5e50bce01fc03e8644a2171e748c24e89888a1b946c4c0ff09d9361e1c2897d8e5a1de24a3c18d031200d246dc6c30b7a425a30bc6a70e6244f22fbc59f194114f621d853c822b013408a8e5c87af05942968144822b01447458115066a3a4a08ad10f1cb2014474589610a0e3a2421a811500a23a2c28085f707ad14f6130918c8a030f3c1f743d79d2e013c7388b631d061d444be411580a23a2c08a833582ca14b421c85648667118425f41158a7a39ac0b08e93009e39c40288e8b00aa36246c38333022a185430b8e9719fa05140a0840b03823a1c19a92af1d060edc3a88e7f11b6475a08ac04f1ce201447458d891b0e0f5c018802f022a08fc29a808108310f5e0b0804f1ce201447458d891b0e05140a0853503820814743823f066b097412f8e7f076e3a0a199c53d1cd6)) (q (ReplayFast.packedGroup 6 0x79aaeece1924d5576e2c68a46a5a713cc96955d988b612328edc74f23b54ac61c892b0abaf060c1d755d582c6466a417d48d0bfd193e1bc875907160bf43a1864f105e1daaae9d0cd0dff196437f835eaba311842bd55cf8f4e1f0a63dc041008606b25d8cc7b07222ec2ae6c4310f75572e384857cab9309cc9be485d8c460f6c2ff47a98f522172ae3c3ad067557162268870ab871adc43855c180ae01643104809845620243f54a3f868e2d02517ca3f145d56fe5a882d915dd355e59882d9175528fe16c8a3e91132ccc6ab8229111156f60fe833ca71f07f411e460d8d4a18a4399860c8d371d1c9c746038d36180aaddd301025556e6355838d04ea1a0441a90cd102e2074432883b0532556499786cd0d960f141e4825101b252fc21881591a45569e2f095a6a3fb00c401991fcab6f140424452bd87164af2aaac5e10d5e21c2183c3070069427e392909ea2a355548a8461f8e9a187a5a0c725168156d635495acab670fbc24455b182e615ea7afc3bd07863d7a84fc735213d56be03e864aab5b132c36448758d5218b433d83df099617c443a86c8ab57188ca9052cb8d562074432888925964542ad4c6a50c52555aad3c73f23b9569640e886505a61b2c965c2212595568e35f87450c3556860868126ab3f19641b24eb1887e0faa757ceb11d5d567633286750589566e17191ecab330b8c1e45597808a010415e559588de1b32969c73525a5564e22b848c948329fc1c68a40ab2300c40ca411982320652518ca7f06ee28c229bc6930a6d563e0b1946eab1b1d2c8f8558b80fa01dc177558981ee02eaa64c68d10e140a608994c89d63141428490289d5f3abc2818eb0ab0f40242818ff4a2af313c1a38bd4916f22dc8ab8370ab0b15e42bd871b0cea0dc2ac1c3730cda19d43cd95818e1e15fa7a5d0151fa20f047a5557f904622a2abec67b0c5a17c443a86caaaf7197c3358486aaf30f441f85577887e0fbaabac6ab0d95554eaa9956107d52ee61e883ea96831cd42a7875695bb2ee456e8b40aacb5594628557382d6049aab8c303226a48b412f823caadf02042b2556d8cd615fa433c867112549ee33686710cea49eaab5c165028555a613582f897730b8c16c8bb8aacf559c1db83b91e81358e3148d62aacf3f5c1dd8f4eaacb0d1c5eb53b188764ec245dc8bb0cea15ea56ec2df15b9558e3248600a7634ec432485feaac3554c0408441042e1802aafc18306dd55760c1836caab729bc1c88a40aab31a0414d5557a2a24dfca905555a6fe1d4aa6ec72529b91c0e0c195508c1f22dc8ab83728a3f1d0c2f083ff0c1e1c0c18c886d0a3d554e30293b1042d5546181839f06e5553e398873b1a294e8e1c993a2aa9b454496ac7b51125450e31687230cf6450c30b82d7119a4b5415f554b84ee0bf4114882986360b4c40e8828a40b1ae4376920523e155267cb82951c91551e0b18142aa8b0b7c8a155438216050a8dfd1bf21e615f2aa0c7310e7a319a2f9c6830e4e17ca8f4c7310e4220f441d87af214247a43b5553faa7a251c2bc857b09fe119c01a553d89fa11942bb553b88b602e4a9cc6a1091d548639b9520aa6f1c6c2bb55358d2a0a0415f48778d2221dc3828772a2871a9c33d86170c5a450aa99c37904ee483c8d991aaa6f70a049bd5531887610529d7c30306e1356e35093af1ab60b0a8d2c69f05024692889d1132279349e3168d26aa1b0c0ca86460f8bc2183a407c447101d357e2dc8d5eaa4b1d6ca924003884a000aa2fc42128bd4b2639892c8901b109c40652798e7e49e299fc43b267d19e639e8678947710a451d54fd81b253f232ec3770cb9529e12694a6a613457c98454af820e52baa55c0df295517de2cd85f68df7195437d552785fa549a9d1c6a72745547e348951e8027054400951d580aa4752a71c38529c554be0aa9358a963037ca58545581be5152a28c42d28a150e60a89438a7871a549e1533981b24ce262bc0ef18ad499e39992669b0f1a646c355158e8a5452a4bc267292d4d6e133935aaa5b05bca3647cb84ce1f2a25bc461096d4c9e12393268be319ec2f8552b8d2e361aa0ac661282950b60e9942caa5305a409348af8d5e22ba9bcc68f26f14bc61c092f0a6071d34981533d81b24cf2992c26326494c7e06f931ea61703ac98552598e724962452c7391149227e0a5889e91371ce444d48998e8e226243bc6bb10ed045602581148a0310d428053e981da4fa246dc3a511b54e1621f93ca89a71d14269528b886a4a2a922c1fd2489442621a9108a1f7011487d467987324e1433c552784ea0e641af55258bc222348b3552387424dea8d8d1552362061c1b85521868e1d528dcc0b90bca116c683848f0cee06240c683e72371547e1c2879d0eed54761c28776aa3707cc0f8808287d318f41f4551988b615eaa8bc74d0c4154562dd84d2a38709a48e1551387da00b405d551184c6085aa87c4450dca09ac32554bd87d652f41f7550da4ca0bba443c803110d542e21b84a70835525e22094969477039423b83e5147602b2009c515020e04ba001c0510a2a004c00180010fd604baa84c04d02a21eeaa83c08100f60bbaa82c24d0bde083e0fc820eaa0716e42a040c5801e0312927c0f3095a074c92755018cca12fa3b3c4410ecd4cd608281572669002601f884b0f7600241f0527381e2) (q (ReplayFast.packedGroup 6 0x1dec3d191f12d6e0d1c60b926718315af6311958cad670c3c3bd835b07520e643bd879f2d655aee2a98d16ad7340cc2ec8f54a1571c9485556b78ab21c9496d56b3861e5acab41c6bd09795716267867f0d994e2e264938a961716142c88b0aa5b31af496c538da27a5a443598b8a90e31a24ae246858bbe1a143af86b504ee21c2451c5b9271913ae1cc82fd0ebe0d9427596831066195445153898e464e2265dc4cd099e32eab5ac4cf17dd20be35c882ead670d441a39026ad6310cc3dd50e1868e0c7237dc37505fa1cdc87086fb169557b6611958d185d56ae2cf859b1a22347467895ab25cd1bee392837507321cdc17e85592bda1beab57c4130a915ab635985a70f0949362bc857b0e1249322d4c6b30b521e12157c6650cd61baa14fc29f055e19da31cc10d2ae5187635c861c881718e43a586b908161862a64c6b329915aae3f782c2ad530fd425056a78162117424656a38d324554b518034ad4b057c0a256a387ce121a96bc5e725ad5a368f7845b0e125a340ea857cad1b5a343b8569980465a62ac0c5b108c25604b1056698d2a1baa93bc6b924ed46e6b3491b8ad431ae4948569f826a15a2b4ec36f0cda584ab4dc65f0aaa123c21e84ecad3301a40935697881a0f62b4ac05500a6077a417c68f0c6e20bab49c5690a895a461ce9636a5af13dc96b568f88b65a04b46c7090aed5a0e1cc82fd0aee15f42ca81732d061e02b45c2750cf15a261148833104e0c6a417c82f0c39147e357851ead0f04d4a4e5677830a595293bc68f2ced477e0c291de8f6b09dc3da469b8b5a1a6a2f8c62d24ee17c2b42c30b06d9557e1c1955ea9931d7c13a94c8a347116c8d154c9889a5322b41d0b706c9477e3a58413271a477c2a4460d845218328c4c73123115a0634e8778acff1ae43a69290acfb4b9c11e485d8a9e13cc392884d10c6217428550e187361ad413b90e090bb217484f567ba72619aca6f56798e0a0cf2b3bc6370dd51ed635b844d0f69570e22995c2aceb1d24b39c7950f2e1b0c2e05129a252232ab38c66d058559be34785feacdb1a54160566b831a119c2bf56698cda45e29f3c54327ce1522948c7350a9e13cc43488630a324a4484f55638e92590aab0c2172ac2558ab33c0ef01a1597e0c79264a9f70374a7d4307860a0c1ab11c1852c8d460eb119183030a597ab32d4df0cd6460ab31d05320ae1d4480e5661a6da0fcc21e86ecacbf19acb26565d8e8e16b4885565b8326591ab2cc7470e39588e1d3962290231974408565588c25952b2bc6910f3a1dc2b2ac5b30af5591e2d7817c8d1b1a34b235653aace408ab28c04700863aba37fd0b50dfe0d4ab21c7972c861e6a908c27305b24842b27c7750e121c2cb25564d89ee16b42bf564b831e0dc433a857cac93063c85856478d66113488d56458872527a958d17325614e4e3a39392ac871aec3d2554382be550a941c4130e961b049415641872a58daa92c6ad2a4958fe1b987110f3545763ba915d0ef158f631b92e69ee71a743bc870b1ee5575eaeb9264ac7714342a7855f207158e635e84db0dd92d062798b40ac2b0e0c8be513b8d0244eaa0bd41711512d065a0875f216a5852b1bc6b5227958d63a691f0ac67063ca8c45f58d0e17d29c0c70b05f61de41ba835e8df720cc46593808cb3196437d5631a0a6411c2838eb8ac5f11049e540a9810e0364054562d8e12152287ac5430a8213e420b42c5858a07f487a562b835a4fa40f05629817206c2b13c25d05dd2d064558b40ac4b16d4b0156238e8e16b43cb536580f64d92b10c5b1225953463a483a529a1587e2dd8796a34f1a748d3561d89c60fbab0dc18f2139460e2d69182ac330e943a48794ac2f1d241d291f2ab0716d41d181932b05585637f88a0ac271d1c2dd916cac2316d4b07c1852a31583634984db2b254ac61be92b0ac17136c22b848aac13136c22b9294ac070e9484b55ff887a0fcaaddc3a50b76425aadcc5d9200155f61c0937a91670d1c1c588b325b555d60ef878f03c122ce4598843078d4b2e081814b2b754af6929812ca53f16f4a21484190824af289ac3a522694a761c0929c90834a7c96d46fdabf61bf44204b51a24e2d42420c58118611bf63d2869d2aea1cb46c3897d070657fcabe83750ab2580c392915110820d0c13a82e30e9211ac2c0896712d630bc5a786bf071a56e4965835f11620bec37e87530c46293c2ff8619074a236c89a928a90831d242c08c2f169e1afc42056038b022baa420c2e3071a0f149658840abff55f42c08bcb2b362baaabec58117c155d6aba8581185955d63d295ff2c0615642c0869d0e4a19ec31685df0ebe55d45a78897112a0e3413b82df0d56218c85a83532afa1d4c22583db0dfa123c1af80b92c0f0ddc5755605a2a228aab01c58117c20e0c97c8183149d58060b781f4aa470e0c1409522abff1c942ac858117964b6c45888652aeb30b45a7862d2ae957f6a4e84472b5d55d633d9574abf71634afc51c78ebe0bf439b91c725b557e62c08bf4abef1afc30c557585be55d2afac43f07e5454635286290e664542af9c6970c0957c62dd879aabdf16f426955e785be579aaf6c86325b52a1e2c68a86abd70e0c4be4a878b022a1aaf4c16f2939579e35586ccabcb011c0228604abc705942a455e1874646d296dc73725b5577e1d2813f0b76) (ReplayFast.packedGroup 6 0x56b602791cea3171aec8c5556daada1e6a9bfc37926fd1ed62ef87b5112656b2305c73507fe1abc3055293a52645cc8cb519d8e6a4672ad6c6a92b591ed63af87b4ab631a4cad856ed8dd21bac07f84e8add73fdc2f78f8ea9c306e4a7056e98c460fd475e489b8c4e226ab73c8cb10c646eab72c379071e444a305c6270c1556b631695ac8be709442f956e386f23232b70c53d06795b7e644858d19394a3e35c928e85eb567cb0692132c1203dc17a51898e6246249959388a55f4abc11848a38b72228a981c6b5072a1e0a881cd1f08264a64981813d22d1195e3c187810cae440ab6ec5b108c215fe0c7857eadb709dcae153018206052c98056d999d2163469d48c78442231ab6bc62515815b562a68d4cada71a9c3c146558c4a1952b68c5bd22595b3eb67879aa5634ac494956cf830a55b2697c2211a5d5a1e21d82670c95228e97388a32d0e347a905d20b0fb15b3681d92b71f995b2e8f483c6ad93562c8a64d3781de033a2d3c6b30b4e1df2697c343067934a628084bc9a4f34a469b86271a5d331e6938cc6ad8f1b0c25c56c588721062b61c4610b6215da08cc09d02315b0624c8efca8ff1114a3f56b38e0a595ab57c1852179558e1d2956292170e9448556918e621df2b46c18521615a260b78083087259ae22184baac97102425d563b8dda1bc4348879eac53080c11d51cf848e473a865c7e9100e432ab0fc0870181289607894e7144a0352b0dd00d1d5a141c7fb560babca3082b03c3bb204d14ae29584baabef1e7c37555e5abca163c62955e5aa3a2fb44c28987104e575e2c08c36ab63115c26d8486904f586c41355af802e1fdc0bb55ababae4bb2acfc4db0d7a462a691cd2327f155fe08187bcaa8b0d44813551d89d609ec610465386f2194aa6fc4f50c9d4e3689c86510c354dfe39092db1156194e85a87af2356194c3b553058d3a5a3297fc3832c953dce1c28f728a6f1d9429b52d7872a55122d4c73b0b5148be3b292d6a3731d1cb0f51a58d26582a43bc79d10ed229e1c091a4904f0e0c0c783710e16209c4534bb38d261baa5c8cba717660ffc5c8518385fa5a24904513d8e0a442a87bc44309d140be34f951c9d7b1d14afb4dd989b612e26b3c4c509192ea61018242968318a43138c3a8a3b0144026851c9167537c859922e91431a5caf24875ab2e1d948dc48418a063af2413c6650ef1208e316938926fe1aa426686c88cab1a94364431b81164cea13dc31b0abe09ec1bc855910820d1c392830f06a230a46ec84f3238d0c760a587be86370d1c1c582fd0e6e5adc4548823063a04a445590b504f60dd432a831b061e21d43a385ad09ee4e842a48543087215a4038807702de05ac91985ad0e8e13dc2a480592cd61aec9c9835b104e0e9c069818503c121d613d83790b0230d4420c27b063619543ce8691068e0c3c1ba87730e0a442c1a885590b0240e42af88990b5a293a32ac4eb04f60de432a8c52904f1a5435e846109ee16ac858966b02e606140c48365229e09c487b47bf82064bfa32ac65505fa1cdcb5b88a904f60dd439284eb0ebe25f462085df0f7e13cc615962314b519562c084eb186d0c6e392873705fa1d7c187831b0caa1e942ac96b70b0209ec4548379104e21042da85ad0abe384c3df84f3156521063af835b05424a5c6b391830bc24c146a5482786f230d237dc27706bd195618d84eb04f60de46294617830a58a218dc61704f60dd41bb831b2462434c3bb869f15ca2bbc571887515d90c6e1a396b711561564392873705fa1d7c187831b0a1a13cc2af88a106a2376218dc27b06ea13ac1a3838b0c2e5adc37d83770caa0bf439b88a910460c6c110831d0252156418788270f1e16b42af83512045209e4be85592d1e139c413855f06a2309460284cd205d209ea9e84f70e8e59ec2a185490f1a10e420b85692b5e186a37dc37506ee1bf432ac7a30eee1a7c57a46178e4a1cdc17e875f0c2e1e942ac96b70b0209ec45583790caa491c2af8e13114213cc6a18d4b0b620a8232ac27b06f2185c2758c528c2f0e2c1a384eb0e6e0bf418796b7115642d48fd858104f60dd430b427b8b020bf439b838b068e5adc4548823063a22ac85a85590e4a1954459884106be053413d933a8c2f1bec3bb87750c2e1a7c38290b32c420d44b1d8b2c8df742d4392875f0f461bf423085b10aee15ec27881732b3e228232ac7251681185e3bb869f06a2581c80e44eb8c2e1c942758827235216541cc8737227a1954b48916705fa16042ac859f0df60d1cb5b91c7115213c4411831d02522ea45d08d1f8e965aba37dc8270c2e160427583990e6e4e3230bc6fb09d60e6439b8827227a1acc35191672352185c17e83471a3e1cdc2cd859f1a3a3444b1e874b0826346c3108723044256acabf831a9a3f166c68f46fb89d6209c8d483990e6e44f4359859b19e113ae2758725104e46a42ca83990e6e44f432a865705fa5adc2ac88ab238e42d4278836502e615e2275d5b108c25acc41391a90b2a0e6439b913d0cae1bec3bd915d0e3e13aaad8c82723520e6439b913d0d66167c548962319dd13aead884ea904f232c43196b7119242d48fd882715cd5afe2a98d10904f5acc34f86fb104e1c7c3bc55218d0a2d2a413c8cb104e0e6417e8737068e0c6c11088632d661a7c37d897d0eee1de438295210c46))))) (q (q (q (ReplayFast.packedGroup 6 0xe5caa54dad9b6a36b43048dbc9ba701b49e54d9380fe4f2a6b9c5030a12364a6b2c42d086637ca667cdc304223722626c5e70bd64ed25ded19f19992c8e33887192e5524966e986610e0e1dc4a0d965b124a2c8c223949d00fa5bea591d65b2836249462686e11ba617942f494930cde198424393cf27ba2c8c6b18bbd1ae237c4703847d0a06333a5dec5d51ae637cc23c9413199d2c8e9e68db6924b37443348661189a1bb46e9892505b22c8c7088bbd0ab22e7a591c4430ad205c40b78d64924b43144928927164635ac2c08b36a837596c626941b0dc61b9c628866f0cc230842c68559180238449c28486a8374a4c6e95413a8260f7c60054138bca31029e6c70d0e3217542e58db91b76111cb7d807d04c2159c294833ca527198438387709bcf17942f594129bbb35bc23c8df096232c442c68b229ba71e7cb8e93dd1ba5376e1bc8bec9ba74a4c6ed879f1ba5376e949965b189a4f346ed8dbd0dc636fa6edcde7077e376c3718ddca79b506c1bf93cca9d7111cb7d53cd989a506c9e689852e35506e1c386712836554452d541ba8361c3438c836729d20ce40379626a527179c2f595f723ae4a4a6f3cde50dc6379a949d5f727b603eca0d8c4d0e1a19a433786710e32198419c81c1252654341d682ef27f653aaa86d3db038203ec0cd950d07594a4e1c481eb0bca0bac57a8c4118a62d5c3939292ae6f098411e55f78f3e313438686690e32198437780fd2e6e57dc19e973982c25c8ab9bc70d0e320ce4afbc6690bca19842f386ef0dd611141308646a79b31349fa93cd2bed5c9eb938338ae6b120c1f651cd8bca17ac0228263239a0862b99c5e70bd214b420c573181f65c8ab97c5e70bd6475ab8dd41b0e1a1c6417582b122be5c6c19c55f78cc219a4afb572d887a4f2ab2dc5e50bce596ab95d4e906e14f6e2f385eb23ae464a6d5d3db1b555ca60d1819724715c9eb91833cae4b160c6b0571b8e1a19c438c866105825c94175833d075a5c6c09c81d724715c96338866105820bac8af4cdf8b0a164466f55d38cde1984ae94d6b8bd617a46b54c4d8f4631326b1c6610e0e069c3bc4c4d8bca179c3208c4d1ac63872b91c1c103e95c8638687170e321c4c38381c1037648f2b8fc5e50bce01ec03c86449ac7179c6b14d6b928e467a6b2d3b91b79358e6b1862d0c4a35aa6b1c5e50bce358c6b2571d8bca179cb2d8e1cae371c3438c85e70bd608f419c970907590aae2f285eb0556504e13182189b5f36f4a098daeae3319bc2f286610bd210f4b8bc48d07e1348e6d98d6f1b4603840a98d22a83b044ca0e57158d82104ca8b5707a8ca5b3e22184ecad231114b7d565b98a231043138c46a2ff199c33686ea916f45fc45b564d81f6472a8e2c44323895926345943eaa03197ca80522d8bb2175c843517f80e248b41cf917f04be0d624a1c2d905c6250a45bd22d073e45fc12f874f0606485409f81831c324c6c1b988b72a360a1c06981dea17f0c1c85f547b8cbe51eaac1ce8f093e41e2ab8d08b20fe126474a54e7845224ba8ccd0751f8a1824324908899e71d1c27b8cf2a14b1184b834d6d8d86115c2614d4b8d7a0164029845723311cce39990a4996b1accb484c918d7e1d14ae04ac580d201b42b24aaf8d7a199425186e8952f1af4230876509721bb425e85b329cd287e21c83d70a5a27c60188414916f04fc2dc839f2aa20a1414395712476347a2bfc57f19222abc54b8a1f116e167c6a548b78706063c2ca859f13e227cc45b4a97952e287e6b68a21143e209a54bd0b32cb6168454b4aaf992215fc65a8ac5155d33ce02a80590a91273e4e889cf00692b1656285a12c922a5a557c57f196a2b142cf8aae996b15fc6268c910326167c2d0858f1a2642c46794c918afe32d42cf85a1194629f4b468c90aadb1d3c182871c8aff15fc52a83a32ada32442ce9623194555b6b3b8a548aff55b4ac1857f031e59322bfc57f0b3a2aba2bfca970b2a510c230870f0afd560e53e956d8b2a55b4b67859529661d1c651859d237a3242ab6c59529661c3c27b94431946167464854b38326560c388871b2ad94b4628885151e0544c623c849b267144ae0a8933a91070f041dd904290fb042c968482b80b252ca3d9c6b705fa0e2c3a18229225621f444190b50f6620ac9049131225d5c4e0a09692ae2303dc07f87eeae1f1a7c3bc570d831e42bab26d64d0cd64e4a8efc4f723bd5c2e1c59064ab4f13d4ad353078d861e943cc40c580ca1eec42487d3018a100a184c6b106110e0634f838105024c1c3bc57098672073419e451f89ea147ab83c6c3098522968b3887f11495c1621b8418ae071be43b5512b8e7e44aab80c7390f0915ce38785730f255bfe11c9516a3071d048c156fd88c60334261554d8d025532ae9c0b1091d22e63af876b118222e4ae996daadf7179c2f28646adf346b411e51978cfa1daa184c397241208a48fc82d2850b0c241428372a30f1ad48cb929310761bd48c352b587ce123a895c6af22551b2e3b792b50d955bde0488034adeb0ddc1af56f38d8a1e8aa66c45b2999353e2ac854d1a9d4f5626e93d4ade329e413d8a64ad0f5a1c310504584f629ba75bceb70a124112a69c6af29a531862cb859d18c15bbe2cb859d1a09376622b8dd89967160455c4c71adde31c2640cc8104f632cab77c27b194d) (ReplayFast.packedGroup 6 0x4752174cda3020a031c3ed965b1b6503c606387fb023e00ec38b87190bd617a44028dc9009e31340788dcd04922ef46d98153077637ac17482cb1afe014c1a68645008203b4047803527ba033a322c34d177a20146e480f11b9a09240278645007635bc69a8d22869b03c46e688051b9200ec02780c70ff631341248bbd1b66054c6f883bb1bd60ba41658d7f289e01ec03b85db0ad237ca174cdf1069a19143dd87d305d20f041458d351bbe35bc3378661090e06841948da3284a35fa056c47901592ef60788dcd018e1fec4028dc9189a1f1433786611bce35bc0cc8d63090e2ef26f3c0a31a6a37740564d358bca17ac14582911a6a370a078c0c70ff620146e48c4d0f8a03c46bf90db1ade021c8c98db3014a0a2c6f390951b85464e0788d7f21b635bc04380c70ff620146e48c4d009e19146f887c50076054cb058dc3297e091c3dd87d30992030a86dc5eb0bca4c946e188051b92031c3fd87db264e0a2c86d80911b46041409081532c9a36ca86dc66f0cc2121cac44d65820a596a078c0c70fb6014c91f8d651b66054c0788041011e453c080812081e3031c91f8d651b661f146b780f10516377497040f181e2472a6b2c0c70ff620146e48dc31aca35bc84ad0951bbe0a5499350959ade031c3fd88051b9231343e2819b1b463774a414d65ae36543a626cdf10bca17ac07580df01ca37346bf8d6f264a543cb8d8dc2900b097c8af4645883e2012063c7e7018e191462648058bca179c4024b8981b2587a402d45d27dd0d362f285e70d8a1b1c3208df6818f031c1a840d5837e07d2063cdc9100a1c3433485e50bd60c3c1a68327018e1e6c6fc80d51bee09345c4822b03f2370c1328219218a1e7a63ec0e50f6d2e266f5870d0cd21e6c1ca892481ab37d46f5870d0cd237e46e4866f0e2e17942f390db28ba500c6f8843b088e37346f784b90a7e37cc1648511092e2e22063c3271bd60c3c40285e50bce031c0a981571b6637cca5181c3286637bc01480d51bee111ca2e40d5a94e34dc6bf40c7864e37ac1878805007631f46b280c71bee03540fc923f1b8503566a3822f1afe18240ec80d5096a37ba063cc7d064e37ac0b18055061e013c402826d212a370c0fc8d47045635fc16481d9019e373400c808f28d235bc20f80c70f6d425613685e50bd601140419691083e37c43db80e501d635bc9928dcc9acb09241268dcd212a37da63ec16300aa17942f3807b18fa091c124824d1b8637346fb91cd24d131f606b807b009e17942f387b71aca51746fb434d861e1f9c1a6482d8a1a179c2f485130a2e37ccb628dee8c8b0cac187834da8163662050c0fb01420c5c1898d992e7237aa050c0fb01420d0c110866f0cc21c1c1a690951bee1d446f9816f229a19144168d99259636440d281a3032e1de42478bbc905b07040df8deb2a1a35fa1a6cbd304420d3407d83430c8b1c3438c9726869b0d0c0b0919317a5031e07280d91be235fc02990d081430d34050814902b2053c6d98d9900aa042cb9593cc814331f405080c70496013c2f285eb0c8a379c992828b1ade00e43db87ad0f8a1f04115800d014919160278dc327e207e493040a1818e0d34021824b009e19bc33885e50bd60c3c18b83131b3237ac02a810b10fa453cb9181d7039a02846d98d7f1b464c940ac882d284a4fc496340c7849617942f3841f1bf24ff46cc83170c8a4ff46cc806100be107c6fb93ef084e03fc3738def09da124c2548d7f018e432c3e9482d81b603846bf8d6f03ae023c06b80ce869b20b46d993f5069a0c5c6cc8d911b8607e40aa93eb0496013c63e8df927fa1eb48e787c1051608b49da8df70c1237bcaa88437087237c42ed8df2aaa3179c2f484192e6614e46f985d11be94ff62f285e7083e35943228df69acb107c6b28427199f5ccc6f7482da7ea0d341898deb062e366407d9738869b36440aa93eb049608840278dc303f208ac40287c10ff620b4667834d18fa42543d686311bed42562f285e7280637e263ec24b2e52370c0fc971f1b9a4ff463e8db30f8255441158d9906260584b988dea98fb1fe463e882d2e52370c9fe8db32d9235fc06c80df1ade37c4b8d90952e395c8e1878317062636646f581610382050284ad3fd1b66016c06b824b07620d346fc8deb062e1b9c6cc90952e455b263fc97291b865b24b8dc28b264d5b269fe8db30ff231f4416805b04965b246f5831306995b260e296c8a7fb0efc07480e11bbe37e46f88d6f0dce0ac41784c7dae52370c06b8221068e333cb8d93271b320b846e68c7d1b660ee406d80e11bd635fc6b781d727f931f606b83430e1a1c640b0973b1afe037c6f88c7d2e460ce2b9dc1612e5706fc8a65729a7ea3734b8fc0e701c60ef46d98d6f2e3b069c6ef571b868608840949193068e370c667932705160b846e68c7d1be203946b7950f01be35faa87c66f0cc2121c1944c7d8bca179ca878df70c4e18b46fc86e718f9191613586e30c89596e0a98120ac17379c14580a4abef3134a0d8dd72ad30f0c6e6555184960c5c115554b8302453a5acc39316b154362f385eb05a2090c6e453cd80865ca29dac6e327692f5e9e68bd6924b4f344928bd6a837179c2f5825d047d504e02185eb0bd2025c0868034a7bb075c08e53cdac1631429dad71f2ad1381e2f385eb04c208fa3a0c7410d62)) (q (ReplayFast.packedGroup 6 0x342c5f2837b16292c4e6848b1306f6323a3d4c43101be18943d484d69b2f17942808dfa8293001c0a48d969b33068c6784d97ac5e5cb433783f50cd202f425e8e0b0bca179c6058c090c4e303a6c8c14b2afd362e2b6851726751feeb968db6829319bc1fa84c50846037c02580070cc205243fd8cf10332068c6c58d7f2d4e4a549e580470bca17ac2f4806d0102110421f8035043236a46d381011b42055c28282530f7933c633785e50cc217a4b8b47fb9b3e1fec262866f0bca19842f4848d07da10fc2ea8db88ff719bc33480bd098a12f402386610e0e06843bc8cf113aa1fec0bf8a9a99e319bc33480bd098a12f42f585e91b22251c2c28cf09b2319bc33480bd097a17942f3806d00d6015c4e686471b5933c60d08db1139653a4b7141498cde0fd433480bd098a12f438b81730afa05242c2858f19e1052638b866f02e615f41fa8669017a131425e8c070baa172c33783f50cd202f426284bd0cc216046bf848d19ee022c33087070ef2358c0d48db91b76363421f9455020a1f4c3ee935d0246365c0a494589aff17942f483f09adf1e3c2e24d358bca1402691c317131d31562f285e9087a5cd25dece09093237fa46cc16125dd0ba624d849f1bf503c69a180a4800f001c078410d8e1a1c5c063c05500b21512003cbbd0a1a0ba42f393c90a5237bc6cd8d99021a014c02b8d7f1b92001c6d9814d01b631546fb84270c12093446c88fd0f5a031c3f28da3199f041c0964c55821a2c2e035806d2df5001e0038d910cde1c5c0cb857d041920b65858b0e821b001c6c88bbd05d214a46cc810d041a36cc62a8d232bba20b2106c66f0cc21c1c1064c55977a0ba42948d99021a001c6c8816b0cde19843838c550ef2333a691c661177a0ba42948d990e0e0c3c62a8779021a001c6c8816b0cde333e6669405090d31565de850d000e36440d2819f035236cc6d18d6f029a03840838089295a04aa626d3291a6616046ac4bbd8abe03c60038d911be603c48cf81970bae36ca078c0071b2219bc330870701e208346d9410d800e36440218d6a818f0ba40038d9100861c3438c810d018e06040ea914f1afe37ac02b92151b92543418c892c841b068c0d2848f041920b66eb83172bee3722402c6e7219d1efe0b5946c869b1b8432042e99bea001c6c886610e0e0d343bc81a505d10d3633786610f7e123c38b834c8f7f37d40038d9103460ba62e68db2841b1de466640c780a6504a050c5e70bd25c12031c16b2809001e00380c71bae09541288dcd27ea370a003c0631be2031c6eb8155000e366408181210fbe02843ff80eb189a37346e493db28350286081804d1be2031c6eb81550076179c2f487d90fbe1f94886841f27de108c6f784190a1a04bc18783171c0e3722003c0631be2031c6eb81550076015405082e90fbe1efc0038d7f00961edc3e2952f0242368c080820d0ff717ac2f480412ded08366b78ddd297d001e17487df00aa031c6eb8155000e370c022941d26b2368a003c2e90fbe20146e680631be21efc0508055018e375c0aa803b2a5e04846d18007002250743db80410ff635bc148820c900b031c6eb952f1b46072c93947bf81ae037c07280e91afe35bc6d9808f18a90ba60318df10ffe0ba40758c4d1b9a5cbc6e442e980c637c405080c71bae055401d910d009e3724174808122bd0ba601d80631be202840638dd702aa44340258d7f00a237bc2f385e9082e5ccc25a8df30b9e37d2050c41f085e108c6678df280c7031c6eb80a11b6655a40318da3020a031c6eb815502421f7c3ff93f51b86179c2f58df90dce475c178971b1b9102860638dd70bce17ac17480a123ae3722174c7bf1b86018c6d18105018e375c0aa81210fbe1f246e682e91ade0a4415542e99b9a031c6eb81a705d11efe0318da3020a031c6eb815502421f7c3e485e50bd64fd410e8dcd05160aac6b782b705d30ef46ef42ab8112038c05240638cde19842f585e9055635bc0318dc305d2377ca0a8295122a244c4a3848f0c8b2bac573858715c5018e0318db3055619c42f286610bd64fd410e819b05850ba603186448557018c0cc8db280c7031c6eb815500c6038406d8d6f1afe0104029924f283a37d46cc882d0f7d018e0638dd702aa00ec2f385eb077e0f0c6fc8ddf1b9a1b9c15581a123ae370c6b78dc903f20bc414580632b59031e1748db3018e03c62eb8df2818f03c40638d9902c65012063c0f1018e1f6c9ae8505280e37ca196c08701490ba61968dcd05d203c406387c50cde1c5c3308707033606646ef8d6f091e1de414980e3014a021c6bf924f069b15dc666432d85d2031c3ed832d1ade010404881991b66054c09081010206453c02a8d98865b03c406387c5177a0cb46bf8087069a0292196cbbd05d2031c3ed8053012e20146d98153065a0484145810123ea453a5dec2e901c203646d98d7f02da06e48a64645833636ca1a6c28b06990ba606387c51b460ba46b78bbd0c8a37325dec0e31a6a4fda322c6451b6620160b6919a8c8b368c1748d6f01e2031c3e293f9051634d46e6834d84d203fc17c86e71bf10ba66d182e9069a37343228105018e1f6c090464582da03c407c8041018e1fec0ab814b1be6366422190e523aa37241328dc3034e377c1479326869b03c40208105018e1f6c134812102ae052c6f98d990886) (ReplayFast.packedGroup 6 0xedc7aa44718786581a22ec1cd20510f7601e92fa86cb15642a68ca486c3054409642c38d3e033e15e82c303fe086a03ac1a5033e077a039c2d11a8e003406440718a5a0f5c018841880df00b422e96a7277a123a023c03f08ee10a493f4045a41246cc853404389324202020ce7d1fde0b447d440379d2e41ac1688fce803b154c811401b9d020b2c7d740199b461d840378073003a0bdc348801908e221dc8fa90c50d76006c3b987052216508c03880750ad20d6414588a10086010401b804712e225ec469895f0ab234d48388ec31ca63a4c1a4834b07ba03649f6401d803a033c4a1801b0032010402281439fce390414a8f8e819f006400d801f8d221dda00ec0190082011415e891280370064238806f00820114039879d05ee0af4489897b003201cc238807511421e74325806f05ee250c6c08041008a3e3471f82951fc90066067801d00e6007c11e894f070611c4038806f0086006c00c895302860d841b287710cbe1a74add81f5032a323a1b2c47100e601c41ac870b226a238a1b0c4710e9201cc038835900360d843b8870b067a2cd419c436188e21d2432f869d0f2a0e944764143803a01cc11e84710e9201c41ac801b1b0a5994a688143066e0cf41c4870b05f61c6cb2b87710cca1a7c2be890d02e61a141b240cf803e253c1c1837508e201c403a856912a6033c1b088b30d350d86238807300e20d6400e823d11ee36143ce87490036050c19b833d07121e3c17d871b0af205cc1b086859066218c450897b12e21c8c342893d233a16344ec48f78e920e94b1285b5067219aca9b40cf80e201d41c189530ebe1dbc238879d003a01cc00f823d129e1d241ac88a100de010402380cf09da122448083a506720cdc17d813f126209dc1c688f72702282c50b89f513fe20cc39595a6819f01bc238894f070601c400d801911b607d463d401f929e0e0c23888a100e201bc00d8019003e01d435f89570f3a1db49448959082a236c06781f518f611c403780751b0a16c423084ef097d256603a847100e622843ce864b2b461afcadd8901245e0cbc9c9490188e21e7447b89008f6b19ec3da48f78dfa257a476c8f70b0623b249ed19d136924c649e85831261255e238894f235a0e94471430984ee0c224a7c07300e20d6403a85691afa59444af492986060d02486c27704ea2432238c47113091a163168627142511c6238892912f64b5c6d188a112e111c62388976891711e47f944719b3226044508971125225ec39896411196218c245828b23ea0b64038807308e20ddc4a983590d0a35ecb0a88e28d0b1c8c0228d831f1617bc3aa447192520e54245897b0e62590446685df0d0e42a4348827305b2205c14d844b0082011c247847112ad122e6cc8da113021a442458d9b1225122e4898d99125236844c0869127f619b4acb82d700820114ace90c50736228435a804712e225ec3989641119a232c40e8869265e02f44a786e30dce122c4ab8685089e11344b48959152e12fc4af83f50b2a16ac2ac911f12c9253e6d0959705ae24a41cd86b51b3226044bd87312c82233440e912f044213ac4a780710082466c1ad86910ef6010c3b987050e160cf419c83ad2e1207040d54da19b42368e6cc89809b430e144894d9f87be41c26cdd3fb0502254a6ccc58f12bd365e85187829b2301346c84d9388b6509a6c2c69d0082011c22d848e9b07010402280471f22390c1488fd29b0325c431689769aff013492a46f38b421acc3794d799af2123a6bec97b1af70d1c4a74c7b832a31ea6bcc45709d934d60388043008e01d4759902b0a0e15a481c4d0b87fe447a684c08701b203c4b0f48a18e5a228267dc05700aa1c6c387834099e300e402593de991f06b40d782bb017532365fa858917e131861e6840090132024095434d8bca179c1a64c558dc213b209cc4272219001e003938502712ef6860940a962b38441298dc49627531c3db4925801a08aa3fdc26d172d04e6003972d279e04e2389c1dd09710526708941f1c0104e60038b1302724f2c0a481a32e310fc637387a4829303bc0238d9327965c641f881f482732c4c0a48139000d0fb618a934e82732c546c98bbd0bca14046e983ed03ea011c38686690cde1c5c33887190e261c1c3fd8d7918aa069cb90923d247235f41b9813b038604e46c2879b098615b449285f70b420e646308cfa98ab35e46c08d7f008e19a433787170ce21c646bd8371036631540588d83097a453c08e81c1038635f46c2835d0ada125c6464bbd87da011c33787170bd617a48cf94d5128e01a40fa43ed8bca17a403d83ec962b5cb46cc4b13800e5cb49c293c08f5309b487f43ed87da19bc33080fd27550fc62f585e900a6023c01a82e98e2e1c640df81b90239052600381490f52001c9e5843d0bce124c88482e9177a17a42f2949300fe01ec03683f1017a2c4c70284991c1d2c4e0038d99008e1c3433487170e321c4c3308707162a1bb4589914c962b001c023870d0e2e1c64389870703ea1fec3d281c31ac648f2589c7fb038648f408e80b1229d1fee58981f48f53179c24991091b6a12643fd4149800e17940a487a90a0236d23d4c0072e5a1ea2589c17f2a951ea600385e50bd2524c6cb80bd0cd219bc33887190bca179c69a84bd1c0233c46bf846b033202e40d38d631b4a37841b88b130f52))) (q (q (ReplayFast.packedGroup 6 0x3b0a7d4c2cd1f514756149832c921f0b8c16f890e8273014409c51cf81e644d28e6c3bd1eb1471607c84ee9dab3a8c6c88ed4a38705942b351c1807e49fa8d9c16f290d3ed621494a088ef02241e684768faf1264a5887d718c13ea61498d089ea33d447a183bd1eb93e867d48fa104ae09247da4fa19f523e841268fda9f53092c12c82551f5146c69b080baa3270964ae65183a59a00d28b4c72d0d2e4ec4928488998ee31244448bac997f312426784cd197d002e165800a945b108c24b8a2ca2bf0b4468450fb893e43ea8acd15908f211cc7255159a0de11f472751559cfe12647ff514faae2126c24b8e8a9c67396424c8ebe8523094412a8f8e800b10a40024143828638cc148490b8b76242a89ac43d09dd0dee1bd82750d165c0c1af510382da03f448950ff8b0652fa16ac29b26720b5200cc053003143ee06c8a2ca1cb07fc10b4c55893252c43eb84028c2303e421e94888bf7111462a444190921f3214fc1fd0c22015c22085fb21f60a7c6e19460a1c347041e3814d02b6146a657cae705b62d2a59bc205047d2cb67318f2f05963cfa592cb2d0b36167c5924b2d966e165c5964ca99952165c65750db80aa015c19b50d1a2ca080c9414c6d80ae0984041420198da554c1f58200a19707542e150c18cca197c02980590985156e2ad908a95770a542f78aec956b3c4c79086c71e512ab65568abb0b2e2ad2556c59f0b362ab277bcf6f1c6251e47354d038ba6174484342018402181266ecd0319b931b6018803306192a562d0859b15291e1649f89911b0a27ea2d4c6b30f0a16a477b873d18d90646185819106d91dd63ba87770e164bf285fc6a704ea0b8c1c783770cba204488d88932b29429603f92aca1472764377509dab82286284ac59f0b36350a814c72b18793f4e2be8111024d3f3e04481769f5f09a413282bc9b371a4435d879d0dd12e06081940c947b03649fb4013809a004c21292528efb03bca1645ab8e62166c3be453f89ee42c42d5853f1b3511dea4284771479202608381788c1f063c30745f385c60b645c0400d84b217ca005c24921961f4c060800b001a20227cfc5290386550a7c8c1c922993e3621b84a929dd3e2e29285be9f13166c46792f30f061ad45a94ef78d5a5c02408c2750d4e0b8c408955891730e3445c4e7d8df2465a45cc3791171096e12d938e99f316642c08cf89c0b1d8435c86910ced03c6a3b808701e1347e2cd8c2a8e2b04c48609476812b025405d4237846e18ecb1a46db888a13ba317c74d0d825704b8a841325ce08e41308e7d0a7e1c546f084632532130c22280f30132026c31786990db514fe973971504c208e4209874d0d825704702853f1a3e04f40b28dc90032130a73ec13f2dfa37842a448af9f3e3e643048f8890ff22bc43f91469c87043cab94e3f86f22f6242cc10702ed1ffe18b92ca8d5f4c9c3ff87df008d168e39f83ff0d5e168c22984f510b2128200cc019238938de00c94e8964700645914d6b803235aa707c0192a3520ae00c882a9c0f006485f460f8032183a702c019220537fe00c9688904f00644134dfb80324b626fcc0192d450c1e00c83069bef0064a9f4df5803247526f9c019236137c600c91c29bdf006495449478032251a6f5c01921a1379e00c93989abf00646af4de1803248ea6efc0192465377600c92389baf00648ec4891803222426e9c0192139341e00c8d069b9b00648ac4dc9803245a26e1c01922a936e600c914e891700648724035803200d2041c019010511a6234847d091511a671c84731c6d0a4672382911f29027e04f84689b6f1d8cb2c4db383060e8cb4e4da7829e04aa4a7c16d129d369601e95ac8c171c8c3054da38e6e43825c6c75d2db519ce3398b8c9b4317acab64d9b8b56477a6ccc45727a936161cb9182808f052c02340d181e60342630c42118c1360e1be964880e310e40384d81848e52e26bec0db284935ee1d194b29a6b13e4b4b4cfd8b624292679c1b92751323e2d68cf290eb1a6443a4c7b8cd65a6a5c6c66724f5223e9e5888e966b1564b5f48718eb221c22f8c7230be12c4e3ae95c2952f1a049be400382a2000a518c03f28bd2036126880c82430064223826b23b1011e0818120800b11dc00487c7014e0014007804690430cac937409381f25624a1b82f901262082516c14b0206145c48093e2942f28c41bc837d1459045e1a08339022e551a509c74b2b81282e50585850b02279a505c9dd0b1e28124ffc06700420e1405d49f580d2016402a806d0e0a1c24b4949d98cbe199425e49b58a12040c0a58b8c930b1c14384854493030e5446f497b82b605643ab49779dee126477d497180d2019c0fa496991f21614483496591f21604479495f8baa3dda4acca070b0227a24abd59f242609ac26d86930d7a115cb06848701ee0f6c003916305dd254e29492ba929f4c6c0fa453b8a7615642a68ab08a772a7c2a98aa68a6729cc2c88a7e8647058c29983230282051c29d8cfc928718ec901493d85260aaa498c5a10b322aea489c01928fd243601c8b1292031f5442980c3001e100247bc03901b21eb2068c4a901a123b60b5948691c705ac88e48d3acea170a459c74f0a7e151409f85c491430cdc971833a900b110c402482381c2520a3b9c67b0e6a154c411469b8e6a154c9c446858d025722238c4711ed2) (ReplayFast.packedGroup 6 0x12c01d81550932003a80dc5810b1e2eba331d5930aaa198c80d52b5a6d640421f6cfdd1d5a3fc41f68ee2a4a717641985243a76e0f0c99c8e449f073c4c7568fff287a3fda7bbd02f017233327a2ce6b267238c2007c00f1cc23cfc7a2925326253c2e2ec922e9cd342546b04e2fa1164dcc8084e29a4fa10fc95d95f488d338e423485cb1d5538267048f428d8f1b1c73491311c5d382679f8e29226239826e7c395071e2db2671ce091b9e1b1c70b4ce199c2338a784c651251a0ce2783cf831e861b1c7bb47cb9e0e3c2c3638f0885831a8424487ef0f960b027fed04d20620efc7bb4f0fa75e0eba755cffd1fb23c3c7558ff502aa50f28a7c183031e170a87dc67b0d022bb2342c20b0d093396921903c99c733946714209891e19d41048dc2a1cb437c7fcc5d921f53d3607e96ce9e5f453cac19570997703d4b004b3781be03ac73f400ba1ca002a34cc6990302116495a418183060e1c0bf8181166e32ec01a46258c4a2bb2767c0e301ca401a71cd0051c72109c7fc4e9f9e9a3b3c79787ff1d3d465e9638fc2a28b19f48a291969def3dec77b8f84a5c31b142738a83200d4b660a9814d1d313ace0a981591d653b068ac90331d8241e4837815528754b5e2218488a1cb3bf47e38317206517f687285fd0ced4b3606d80e11c3d4b1e18b8ef8a57f16442c18bae8087010c84652bb89121a7493e848d08b20fba059c0b3023a49e295cc45b257149e635082a90ced48ce0a581551dd1408691990129e5b1b14810923e9d9b3b3479a8f2d0ffe3a72747ce8f035d49be0a681591dd148ce7d586091ffd486e05b81f303613a3e0d680b9070d32ee350827f0581003e65d800e8017401c7e390331dfa3a3c06e814f0015481e18c8317204d180e1568602a39b48cc9374ec79d5a3b1c3638ec0a3073ab42848ff6a2035bac80945f395aa160c2f950fba45e401a86fd0df1e8d32ce2c78cb2a07f1b143d25021967e161456a501b89121fbc22b843f111e0f3c25c501583c2014c066811d0e3a53dc33b4eef829e3bba048c09101753f6e9c28f3696cf003c5b34fa585c62c6276fcfd11dbe0c5c7d24f378cc219bc2434719876e3cda38bc6610cde123a0c8c36b0322460a08ec7190e2e04727b6c10b2d493dae1bc8bdc9e771c8493c4eef862e002a6c8c4d30d7e1d14a4683eb0c4200cca208eee96cf2d9c6c885091eda3cec3638f6a9ec705c4ab7921a9ddf54f48444ee181ca426a76aceef09110ace15992069d53115ca9c4e779daa4732368c6d11ec538e68018ea91cee38e47fc90fb1dc10ad615182b50ced3d7e7af901b07823f6a7f9c665257d3fa632f967099c318b43148ce09f6310e420d4fad9ef2172c7c14f718d42123200dc01b1fa13b96a359469032932366468bfe97833b9480a83191f591ed676d87b485730ae4a5d47b597a62f345e18bc1178a1ed45a24c39874a44025a0c6c5168218b461c4e6f9fe63fe473b90031c72127ca7e4b7d82ca38641a8813f0acd2cb62c2859119b51b4681f9021076a405a020c6d116fa3ec40204331a7223fa41e183bb204103167378b671ef22cb47a68f711cc64aa40078f2f00760554213860901890816198820504850ac60d682b1035d4ab68ef82e305be18b456c52a99eee398c24f8f709cdf0144027804b1cdd49fe1328358a3fb00ac8fe5203a4a2111c1334b37830605fc1c3821500690c8612f8321166d40fe1dc83bf207d47de26696b4a1bb4da4a784fa1848a09047d04f639ec63d341d88f58801311f40045089805a56427dec5d90b9a42227d8c2df16f90cbe55f8cbe861b568c86e8205065e0c32777c4431af12b3656a82df05c6160c5664abf85c60b7c5654abda4062afc3148abc9dcf10e48fb4edb9db6408477783171f793b6e7d88ee706263b6a7d8c31506323ec292ad3ff0b7a4fa2901c62d2dad47f60178194a2031d24450411d823a36e2877c5e923f93f7e9f488db27fd0a9e15c82a70426372433b4d919b222d9a76acfdf202e0f047ea4d91a1de440476a8d9084cf192432082672be5473679f91cd1e993a8e36184bf0976117c20c4cbb81ce32ea5b3cea31d3d003e65d80eb240500260048b67007e1eec3e3847d28ce003c93f4b678f8e2d9a7f2c09d00693a8e74e86c71d453b562628ed50d8e49527efc3bf07863f7a7afcf5f077e3f9241cc03d0bde10b441c5299831600d26c8d0ef1b223b3a944c609179d4a0e02b825d01050356077816101a93896a3b93131c49340e2e985db2011156e681855a9fdf039406c8e8e9e233c447f2835d1fdd1b4636286d09f4f3e9c754527ba8d202ea939c057010549be7a38fe7077e3f727d3cfd51dc21ffc7d35269a4d242342139078a4d310c42119080a4c339fc99c8e409507133c2668a829fd33f541dc8fe8a4ab3cfc7a28ecd08623642929d1930fa532fe2ec85cd200503b602980ed010532ee98f930b1ced1b4665f862d19751b3e2eb95b88c9b1b4432686cea49f3f747a383b91fe148fe7a3923d8bb2401a56ac2e305be2b526bccd7909dd48ee0e08548a4730b8c16f8ad8a46b0b8c91a45f38be648d616f8acca4670b5c91a83c1077a3d52917d03307863dea901c0dd1cc547d63248c910105477e1718aeca10b016421a8082967717642eb90848c4b18b43128b3a94530b8c16f8a28a3b3040c09751d78bae)) (q (ReplayFast.packedGroup 6 0x5f46fb8e67031e36841d346c7860e0cea34cc00f0cc7293c2c08a4a8c9724c454a8a9c8c0b35ac666400581ca0012037c0b100dd045e38d8116815b039405645ff8cfe42fa293c04b11ed148e1ca91868a43026487844af82964762240c5e71c09083e123820e88e31af46ec44698b6a35ea22fc45f1a69104e3039198881b1aacad243ed8e5a1b2a1b3c0e112190cc633a8df284df163c5684267a2be3fc2103ccb31542161455441e794520a72059c2350679025e40490de801f57740074041a0362e742c28b94801f01040d48041034e003c0f380970166099c02040b38166003c0f38041012e591c36284432776471489984a90ad205bc10340b38082069c04b8041001e079c36280b304cf591c7bb82668167110c899856902de02ca133d6471e59081e23580b91f4a3d1c7598f8283cf01040d3800f24fa0104362820703ce1a743b887050e12099c36295fd21c9099e2219133095215a42dc95e2840f003c93e809701661b14afe970721c902ce2dc841303c1003e81f80410352081c059876d0ede1d8402081a7012e5bcc3a3800f03ce4fa47ed84572d8e4e5c36192790a5a148480a400fade6081c04b8041034e02cc3b686c52aea04d4296949d0ad23af421f920304ce0e149568cbf001d099e7de8fac840f1b141b341e7870a0ca2059c041034e110cb4f804103521b1422191330b72025cb2381e1011e1b142219133095212bc02991c508d612049dd876d0ede1d842a580b3023a51241c1828903fe43c410386050f463f7c6db84f103ce2b548ef923905be16042ef872b16de471c5ae41e79d56173476640418662025cb2380411999032e0b5949c808301040d2826703ce38a493e8331008205ac065874b0a4e5274717915919c209ba065c041019655cc0888029221e05aca328569087215242dc80d283cf01040d2876d008205aca4e80cb04ce1b140f383ed1b5e10342e68ce2881b077492943ed8ec2390a065c041034a0fb41338041012e443c0f0852502d6527486f8f0b01950fb602081a50082443c04b86c52aea1e8a198c267008205ac88e848884df17347c3426780c60102102c20303fe09ba065c331200e11e472040c58e8e57c2020c0972c8e010406280cb0b72198c10281ad02de07140df8569087e33348178acd23060fb2102c0c5019616e404b84bb2c8a06b2065c0c5012e591c0658ccd091206b421f949e8197031402080970d8a49f471481ad02de57f42b48ab51d8e10e4082848923ee3b02020c6c50082032ca4087a28197032c06280410b7205bc0e293e509750316065816f28090106065816f293a1b1473380971e9a01040e381c5037e03bcb79874709a61e6c069865f0aaa00b40158eb10bfe1e9486185690102228411e91f70f69010606586c51e9a22b40b78e67012e591c133840d00aa070c29785230a5a04ec6ee871d0f46134c3cd82050aaa3334a4e83850ad20314020843f157e39ba206c2670d8a025c0f483678b761e8a133c6c50f4a025c065816f293a1b147a681c90382591c2b48439087e0e142448acd08d1060607e84ec8197025c0d640c5a4a244e421f92c32519025e0d0818506ce06e406281cb03a6025c065826703010f46382962c84cf1b142068266830333341b3809703060e1c02986c51d520f44afe83e703010f461b381b9018a074404b805303a6198c2548183070e3aa4221856900fa1a649739577006608f462684712041099e714902f09122b3491f409786ce025c1334367830a0684a3283670b720f440b7856900da02046ff43d186ce0f44209c5b9026a14b4b35856887a30d9c2dc80c507a2124c362927d2bfa519495a840d1c52437c8ac9242881b49f422184ef23de1a7438287091af214042a4436787a2066c3629707018a38a48ac8367256a3c2c77b43d183360f44062840c87a3066c06286c52e0e33342358489087e15a4034836707a23cbc1e781810a010d9e29281d506cd10362dc849307a30f442358ccc87a34ad49218f4486cf11c4198d00722aa4982197c1d505490c367f88ee3062a3f720e6c1cd054b11c4927429d9dc60c7475640c5818a025c0e896f30e8e4a7c133d46501a503160cd80c4840312ec10091fe818b067c0c286c5018a079e3a387a2818b1b140f38e67054a07340ea80c5097610e420684130342198c75887a504ce0e1414e42018cde19a425f40c583ce1b143d2876f0f461e34aef82a5115a07341b381d50a1a05fc0d08385018a0c34223949d230a01f43258649040236446db860529ea1944407430d865e10e429090ef061a105a197c54909f23ac414ec32f16cd031636287a528ca11ac76a848d087e0f442b49577018a1b1c14e8e0906623a7a363c6c71c1317642e58e2d1c111b1e1988e2b1cc64aa499c43319cc232fa062d4bd271a435c8848fa10d8e0cc406246c7957e176471c43319e0e1b1c70441e7854a479c0f383311d3b16e425d41e78a4e14bc0f34e678eda1e92198c2a50d8a06843d185bb0f3615548fb8330854b110c3628e670b7215a4a3287a30f4a01f4852876d0ede35b42068521267e0a94447c1a11af10a963618763111e4f2ca5e8db7054a4a32733c6c52e0d398617182df15aa16045684e2d9c5a399c7508ed3113e1f9c3f587c50faa02a416d8b889013173471747cb81162022007c7cb1cc23a7479a8f3f1e7a) (q (ReplayFast.packedGroup 6 0x1de46a787050e3e290458b858118252c5e1c78f8910da166c39d87811196218c2c08c17183a4c648ce83f50c46189c588d4d718312906611838f0e76167c3c088cb10c630546198c2d233a5a843138c2e919f2c5c2ff8d128c07180c30bc5830b022fc2301cbf50a67163460a41ed919e07b45208c9f0b1a322a0f6ca41119e185c3b08b110a6607b43488c9d0eee3d6c3018d7103aa1b740d84b1186ee2c4230bc61717df30042c68c20919f290461e8d91148225f48ae87050e121c7c6bd84b7071e1cec2cf88cf0f02196446688cb17de2fc457394c9180530f661e86171b232f742c68bd8987b185c61e8d7b97e616346094c3d92fa5c3c38287090e3e167c1c7873b0f02232c0c2857d08962fbc2cf838f0e761e044668bf12a42305a467c59f071e1cec3c088cf0f62232c25b8d7b17df13cc2a6884d096e06140d7857d023e19ac285858d187a2fbc5fb860b25222fe26bdc59f0e762fc46018c1d0992154c50b85dc9483061485d41ed8a6616cc2738d70831b29040c685c30f4632320c6c0931482353c34e869f0cce197c3b0915d0f461c24702818d03d935e61de8f409a9f1e8c3bb418da14a06340c48127156a06d268cc07b00fe049c6ef4a41949a29042e18aad01261a443bb8ce51efa154c2a68c1c99cb14ec82883c11b22257a64ecd4f193a3462520ca4114b532762a9854d1a7929060498a4d148214ec40483ad1ec929062cf873b0d221ddc8ae871f0a762904b4785c709b637cc50b8a56948314ec2cf873b19ca285c1d68602942f0efc1da94170ead07b62be857908c2171a049c1ed1bde024c3d08d531c0a32340f68a41142e16cc0c284e721ba06bc85e91cd09fe54a2641cb2106ee3272520c0930f42381464681ed1af2024c3d08c8d0b8e29046a98379191a381425684930b1e164464180b9075a38247a24a418f420eb452086ea9af316cc30b84e69a4b0614ae8409383da37bc049495f9bee257a049c0931af514ce6bc8d2485cf1394271808281271e7c702853303da1d9471c85b3030a06c40d78611286e03e42be870909fe024c27182e70dca1ea48e642e7acde54a46a991cd25d238b2049ce050c22354c9a88081088a024cb3791cd1b5e4e7c1e08f2b1f020a3c1734e39942e354a717c07f26811b7636a86dc9ae335c46f9c5d70bb2412a299c1ed1bde14ca64bc27f006914ce2998c968c07175c2ec904120960eec3738fe08a6737cc30183ad0f3e1bac299837914811bae83385d71ed1180e6f98d7b0f3e07b40c281af1c0a16cc0d8935100fe1bac22286110c051bae3358fd28c0706c434a86eb055a180c8cd8e2d9c56497c7c08f871ede3cac28193be9c57175c714c3bf20710ece71483b307623cd2714cf4b077a3ce2704c5d7076a419a702d22d1f0217547bd4df39af637ccb0485c69be7185c0f64d7b8f3e32324afcdf312be3df2546ca8d0b1a2aa2646cc8d1af537de2e485cd0b963dd26f9c5d70bb2420a36ec6dd10df03e404a45a788a621bc2d34ddd88a621bcb5641ed83da37662c78db78b0a30526c8c6e7201107b66c881ed199a34443d08d7b229e06c405c8b3f05e236be7a38da18bae40326c8c79f1a2207b46bd85bf12ae33326bdcf850bae423a688d0951a2235420f6c37b03da32b42c08c9c9af317242e68f5a83db07b464b4d719eb617547ac4d259eba175c8284d118b2e39a20f6c37b1a221e7c64681ec9a23350c2c08d16991b17242e68f8083db1e7c6468d611aba0e3ca8e8553211e3e0483385c30b7e07b40f781d503b607742498f251e0252647494c8d8f3e160469f8583071e0ddc6278c8d15e6154c05c908f20ce432c0d84c978f3e354a1bdc5850b1e325c2c785851a4a163c2c28d1106f2167c1bd4d53a0a620c62eb8f6086f70e3c8c08831119205cc85a87af03620dec66680b916312d9e07990f695931b545b34a8195922a04538827b155534d634a916a987b307461e83df17f93396545858d154d338e2dd923b0f3514aeadd813f0d7e30e2100c52b0401335e36a957a997f001c23e84731ae132ce6598d210b06332a659c5810b1a336a62ac00707b602e438b4b9582e2466a5b3c6dd0ced2ad607c91b095433be478286091db92a5683f90930c123f32541d1fd2112044c7f24a37a57e2dfc2c28b848c77111c22186ec8c331ae431d8618926310fc96b490d868e2f12480c05300b212ea47bc06b00ce0bba176c2eb05da020a456c3a3237120261c78395146d1ed666b83df1aa51e3634996388edf0e3437d46998d062bb2246c69909191b2ea5f93431711003e00786c521fa4d942b4469988b256ca302c6051ef6173484546058b9617647c245ada44e0b241668e7089ef108c62a42c1879a1084202429d913e24043f541e7820e4f6204bd2930c09003e0f3852902ca0a7427b800f2566527404b429d83ce09860b2940483cf003c959829d03ce098427b800f199a42cc9708a832bba48ba14ec26109ee1b1493e95fd0539079e00792b30d8a13dc34c86cb04c2003c286949d02d616b436282c103cd1b2e93e95fc8d33098414ec4f7053916b60d08f33040d0a7686f95dd1ff109863628261001e5c1c859820684c3110c27b800f0d8a143493e95dd04c24accb83856925ce05ac55e8ce50539098632092e526d209848b244f7801e1b1434c876509ee1e8c647967b0b5a) (ReplayFast.packedGroup 6 0x4c52338c0070bca37049eb8d8e85d30ddc5f040a18e1a19bc33885eb243a36e408e8d5f05d2070c0504d739ae6001a6e0c0071b8217bc6f24fbd8dce0bc26dacd8d287636d24f6c5d71c21051e29c8146936f001c2f289b713b60f7c4f64369a61e0da2733d401282138be036806709dd373e2af80929a531a449c14b879c5e34a2517cdcf170e0e346454613ad06184ca488d2890c312644304a29945228ba677ce6719dd15d63b285749f73191c3764fad8b8a3ccc2e34fa594860d1c52b4fa394da154c5324fa1895a49227c3c0fd21c512f695c84bc9f0b414c2ea904e8ddf572c3b844d58de213543774de39bc6419a7c1c6932bb13dfeb0e8d928c2734a430996829ef71aec35e85c49ef31d3c19e4e73a1da105a547ca8f151629cc2758a5e85930b247394f778e624dd43ab4f75a2fe59b2775c24d02712f060ed82a48d8f1d3c363490daaca166c2d08d312162243218ac31517823bac18b8fb89eb73cf47ad83d09db34b347508e308faf1f5c80345ad8b5a3fc47d582d11cfd1f5e7ff8e7f1fee1f5c78942438476250c121431597820c541898ed89edf1854b9b483984a620e27aed0e907513d6638d8544990300ec3dd42c985923202798c74f11410aee98b8f591e610aa615482bb0ced3d5e91c8c489e7b1c1438485429cdb3d7460e4c339e7a30ca570cae115ce2bc413d8ade8967034c14484b28c5f179c317449187ce124269ccaf50b362baa640c2cd1cd92e668628f5696b30e3c5ac4b69973a2da413d8b7896eb320469c4b6596ea2e6413d8b649eb317442e78f58957f2afcadf4f65886e13b27aec347178d3d6e962882a9eaf0a0434f8fe91fe619da739cfa31ce53d465e48347184d3096618859718493d3e8fb92de9e9b4f84624490d921a303a7a5c43d0301033e35080ce9e8b10dca794f438b7a4c1a685c06b00d20d6486d473f8e7e342a79fcc1917ca09ec5e74f3d982a2f8413d8bca9ccf15347334f31a09a176c7ae4f2dadd24672795c3a3272e1c4494e486188462182785c72124e13c1e45381d525e13bde0e18ef69e0b0d0419d8e1909152eae56a8baa9def06fc25f4ef1872a58dc88891ea9ddf00cc20c4d3197960d1c619473d8e761cf25b0c39507262d82637c721184d1ac61c886b124210a6616c827305311cf639e8c6e963734c4acd8b1a9dcf3b1428490729acf4d7c36680a30896359a638cd4d18e2345a76ad0fd1bd50f561c583d49da71c843a94b59872a2d62637c73118dd3296398873b19490f5639083d49b470b5cb344825906a1dba287d0ed08350f5617e937f0c9e194c28788251b45027e1ea809e90cf469487584708d93219c3644ecda0a63bb428990548ed7483c3b5868b15d91936262864c9d8f0d1c6c24ec18cca121a75bc16b1dcd33fe67f8f509b6320ac25d4669a04a3bc418b8fbe814319a405084c28ccb199433586e8955f2abcb414cff9b6240641e18fe299df33bc2ac8cfe9d6b436c3634b3b8b922cea759c0d929313ac67c08eaba0ce0ee481c4ea1a59a03647354e9f8116037c68987cb09925112159c2b305dd39de6f3857c9cd339a42ac96d49cdf42948c84e69ad7634ea733ccf50aa633ba732c265042d398e660858d0b22345c2a996d899831c64660407780fe01dc2764cd39936154c64a4cc1998215646694e439c8615642a68c269c87304c2a98c1c9a3329641bc8a448ab7390c2ad8d189c87156c7c04e398c7e18f404143d3887a0f4a716c43d17713856044808b1c3d382607e90d89bef36ec4f38dbb0b1a270a6f9c4db0d7a51d49e240b38e1e1c6c0594de38baa418a6dfc70b067936ee2c7859113652a36b2995671eca0f0c7f5465f8cbe2a32068c0d1005a52a26d8c3c1077e3f626c8c6e721f9353e6a787a09af7008401280b905124d826bcc0ff0dca1b6a694c6670cda1bb268ccf850b9e3dea665c105299e4d6238cc5530a9a332a1d9c3b31eae1c647a4488391063f9c1da8ff09a270364688c7cb27364c4a672c0f7056a0252654c3151b4d327e75b85030a0a3ad25fcc5091d852e4e4be82c281cf039c7a08e651e9e3b447778f308bef17dc6544b3ba012175c7a14b23887a123a367c6cf1e7e17547a04a9f96763de42ea8f7e81cf2a7c07380db1cf12a7e7a080dd1cc9290654f96f115611dde3bb85590a9a2e923bbcb9b0aa62e4a36ec43d086e0f62285c5590e4a142a34cc68b0d31197e2c7859115090cde878833686f71cc4873875486e31c8c3aa41ed97fa189c5fc409381262c8c04987070cc21de432f83710eee06340f6800707b60dec36e8c831a223cdcad886e70b7e561c1e08dba8eef024c62a86dd81261c1c330877906e2333232fc7a103190dc66b5809283db378c2eb8db0831b38542eb8dbe8127024c0c681ed1a9e1a7434f86670cbe1d841b88a4112bd0dc68a781af06e20bc4520830b2a52344a0f6c093031a07b4348877722ba1c2c4be876119ca060cb0a90c3070206bc0d8837106a2443c3368675050e327c4af81e10dba03e426d80d2993f327c43795891a2739dc2ea8d1299cb2ab42e18ce50a763df2689ce771ae217646bc8f4e993f16fc0ee84db1a5256c261ec1931b9929068528a41036206d40c3812694832ad48e280291a3107b66f7818d812606340f68a4117c216045ee4a41948230dc58bc581184129064be86030d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305211bc7310ef654741c7869d15d654ac05c90c7070a40bc382896d179630b460a8b0d186258346038b4f0d6658dc13b85a1119a2c5440e8627185e08dc9028b931b220b9a586d1431a5613143f74509820614240914af79e16360a571c05524552a5e26191cf097128e693290ad215d22e67d69518904b0de413b88b90dee1be45898824944b4e5c1d18711070655721f6c68105c6205c43283ec8c6f18dc8f88651298926fe5878b0d15ee0f5457e47199e1e0dba0f6cbf30b3e1cec3428a39227e232c43188690d4e1b140f683830ef61e8c38c855f20ce423c4df964f0b86330c8be8a24937f167c847838320a61cec3bd856b231e2a5c2e1812907ea0724783927505e20f04806468583da1a141c186910ef21c2438592ff2bf22fc2342c9bf104e33642c08cc883db2f6451c8bf303da2fec5fe873b227e232c43188cd102e2dd4311862d17ee25f4a95913916920dd43428ae296eb427c5f841ed97e628e42cf8bfd25e6232c43484eb17861a4439d8bf1162a45c4b3f81ed17ee1cb45add2cb10b928e63bd8393072a28bc1c18a3922fa2d6a5b5c6a705c61a041c782750cba4b7444995990bb21b325aed0b50f5e39f43b74b5986f209dc8d590cd10760e349bf83471677175c1e34b158e625b9c9794a3f8d7218dc9c642e585ca28fa54bc73b2402169427a912887db2a5c10583ec961708dc1774ad5abde520420c4a3f96b228fa141c283192d2b2610390bd0cbd2ad60a88103268d2abe9658ec4955331e46ae827b19592a2e34a866e95070df45754a7387260e545ae4a4394ee54745314a3f96d60e2c5bd4a2599a2316c51f8cda93db09ec52149df95aa355a4ddca7314be09ec545457594fe2b1c8228aa8800f001c2ba49b7800e3d72259c00709650aa600382a89177001c672486f800e35ea159c00705650ad600382b49023001c4374805800e2b223dac0071a691c760038a828e2f001c55a45fd800e17f215cc00705710a9e00382a6853f001c14f4095800e0252191c00706451c1e0038e068dcb001c5124119800e0462363c0071bf519de0039162813b001c04e4537800e14da338c00729d914d600385348137001c04d410f800e043a298c0070a6119be00390e88cc3001c33b45ef800e1c72202c3cd080917ae36184d32c7e43ac33a96c68bd32dd462445e7868e31222f2c7310e762ac2121d1050485157686d86c68a1f1ad4778447f955e12ea23bc54b1675105e84c850e869b39dc45d421d9be61bc2106c74719c505263728ed4823b028c75040f181b203c208bc377102104363878116814311fc716409780763ed2009c151002500260f58f5e800f002403680690ad2002404b800707b619bc330870701421de46b181a50336123c6b9919f021a160c4ee40a18012025c00383db1bee282c38b8199233d002604b800707b619bc3308707001205bc050811d0ef2358c0d2819b091e51949628569082e20aca02841f1b2a382c6ba8e011b52142423b411d812e00240b794051ad6001c1ed8f371999028604b95e90013025c00383db0cde179433085eb1ad605246b9811d014208341a690c52526358c373821d091e105c7088dc71ba235d4659842b0aba038c1278008869b02840a4811d1ae635ac04b800707b619bc2f286610bce17a46668c4d08d61c5cad881991ce60d344dd89b6869b001c7088d951b5238040ab943c841b001c1ed8f37082e0d32050c1491ae6025c00383db0cde19843838d27069a08343bc8d630336123c73780a109cd08363d2820c869b052408e8e110baa382a106c149023a35cc6e041499ad6025c00383db0419047604b800707b619bc3308d73023a4a4c6b1834d091e32fc5f8411d9ae635ac6db8c1e812f001c1ed85e50bce17ac04b806b00ae0164585811d1b5a36f45048dab0432431450d859118aa26f208ec09700d201ac03685eb023a175c0a48c55042e15a4585805900ae001c2f285e71b8a372c2a7c5ef1411052604b811d029216344ef418d8a1a2b1208ec097161601a4036856913d9025e00383db0bca17ac04b818d1e6e110c62a93f3023a4b146c694eb042e14246de8dab182d04760c6800707b6574c62a80971e6e110c38b846b0cc217ac383854f258a15a4311821702ca047471b81a10ef20da4338454f800e4b142b494eb02ca36546ce85cd136a385c9e48e00831b063420bc5e50bce153a0c6c0970abe519496294eb1b7a1764705844321ee15a48598171199a4a4c40293b8812f001c1ed86610e0e06343da8717012e163c2c08d73231a467c20b81a90ef1105e2f285e71aba31343138d54812f001c1ed87b50e2e11ac2f385e5031a4f4404b86610bd617a43838d2709c656c420b8cc5218a1de4ae981a9043a36e4733810119aa07bc2eb8dfd162a28c266acdb5000d33162f385e5031a26dc6b58c4d1377189c8e88d2c936f34ec2c28d6b1a411ed62f385e5031a153e3da858d0b06153c6b58d1b0c4e34723dac0070bca179c66285810a9e35ac3da454f9ad632ca0c6c09713da36f204bc00707b6025c79b834d0319025e9e8834d012d05262f285e7138226f431389ba821b016402a8b0b021a26dc0a480570bce27044de8cc50a9e372a3dac7b50c4e3352662c5e50bce33126e0cd271c39363e07f84431be1357e13693149a4f17942f38cc70bca179c693470d84d2) (ReplayFast.packedGroup 6 0x384122807901021eb4a5783670f9e401c23594770397124c27441919fba011c7a385d1258a4032030cf4700c205340ad81531dc6403475681db08ba0c9c0eb810b11c640447898f6d07ae39fc7fb850d1ffe4084133849f0882101a038c0471e8e39041328f8f007a01e4040807d09163eac0fc826d202609147f881911cfe01c41158ee303b2072c8088f130ba24034469822f02a627c68878eac91a710c42168427200e3fdc7ff84a9079e14b4a39422f832239fc0708fab009e1eb41b387c108d6174c1c8822f200e3e34810422b848a01e4040807d091609b41328f8f1f5607e401e80471e8e39047f881911cfe0384809814d06324b14806942f0fd604c45bd85131e26074c80840719fe2011c7a38e4101c209947c7803d00f2020403e848b1f5607e4027826d202609140388ee3029a0c6411587c110161eb43f68433085a502c8068ff7045b238c7564071848a01e4040807d091609b41328f8f1f5607e401e80471e8e39047f881911cfe072c789807102b6054c8068ead11c6042c7fb82670f8e201c115822d061e0f5c81042679c820224070946680e3091403c808100fa122c13682651f1e3eac0fc803d008e3d1c7f881911cfe072c78981d92022038480980710f8e208c2e885d308d6403480390f7288e3e3424994710c3a3ffc810880d0b3e2ed2038c04f100e1eec9b7822b045a10cc7ff830f0c0e01c4806419181c23eac0279013010e0b44a2b87d3100e351c116830f0632181c8108ee300e240340ad96b0808f01e4040807d09163eac1328047037206640dd819b1cfe39040a18266808f10040398ee300f2020403e848b1f563c4c02381a5034e3ab4720814b011206448088c4d0ada39fc0bc81c50fea3fc43f48b7a832301cc77181c7039239fc7f880d916e9011e78980731dc601e4040807d09163eac0c88ead2596011c18c87d91fe21fc40e481c5202239fc2b687ca83233f9c789840104ca3e3c01e8079010201f42458fab03f2013c136901300d6068c7208faf02860224469836906b63f3cad787f707961f240c88a3d038a39fa469cfe724fa48c455d93708a23362c808440180e63b8c08381030ff23c4a0a3cead083e110c21e8437201a3fdcb0d8fff02ae0f3424f851108024d3442840c99e2640442b6817880e7058406a807303825ce403d9191200e032407a8e41295639fa064ce7f0926126c8aa9011299614e44f8407381aa39fc8878ead02c201547f88073028e06dc0e18f132022041404581f3189a3f9c1ae81770fea1fdc3ee87d52a5e3f7406484930936127c8038fff22063d948ba917f06de0b92064c08b01920b44a3e8faa828f035473f8073022a443c756803b02c247940a094c303ea4644789802f01ae03d4803808b1c8244c48088953028e40347ff915502ae10bca2a80f10fa60a2c1a782170f760a447ee4073861e3fc48878ead11a606dc0e1813f1e264044082808b189a3f9c1ae83b1176205dc7ee805d0fea1fdc19588070faa3eac03982d122de16745b84c4d9e26022c08281f3034e390406c91310ada401c0bc87f50fee1f743ea87c9266a3894a5f900d092611ac87b48d3817a443c756816103ea464406b80f5200e39046268f13020a11e489886af267240442b591550a72234a5d8c35d076205dc7ee87f706561f545d84c4d810e3fc40cd8fe729820ec43e18fdd0f9e0cac5d8d4571f552d865b08bb097f711146364bb984b204e223dc0e101b639041948e7e88df52fc5c49477010e11bc23d912701492e5e0408245082a0f2c8e04977834e3f9a3fcc1971d591ed697b94c08d93066472046af9d9e0224337c4792646029a31fc56d011244aa15cc4a725150aa60ac814d02a63f747718ead021654a2076c483087a2ee4241843d07e6375407c8483087a19ac3da827f05723e3c15484932cd20a2c2f6927721a618fcb9b8fab041e1fe43e7866f172e03b402a8e7f1dc61abc75681a3033a3d1c78980db262519be6ea80f9090610f433582a91fce1a5433780690d92383c68c46c99baa0ae47c782a905161b2475686af1dc6058c8e646c99baa0aa40b491cc8cd70254347951287cf0d848e990fe842b25dc72d40ff86fe37bc1f380ff0cee2e3c0c186c922f602e410a81b50cd646da10ac37f1bde0f9c07f867705022e3c0c186a10d9221ec10a917b017206d4246807f22991b261bf8b8f030645ec140887b042a02e40c38127286201fc2448d890cd71b9c817820689233fbc84d40ff8cd64a548bd837f050221ec13180ff0db20bda1f3c3e7030f0c2c0c3926487cf02e41bf82811ab60cc489b887b22f6098c350849124ca0c0c1f386bb0d91124605c837f0502356c198913710f645ec13186a1030e062c1f380350db21242364c37f066202e41408d5b226e21ec8bd82630d4256ac18583e70db24a521f3c33121fa0bdc09380fb275a06ac1f392988c1b1aac31486c90c192fde89e8d28977b27144f48587140d24963e787c1124a030242cc35d10b12dee083831902552dd618c8bbd28ad1896171862496932a6413d8a9095472b0413d8aa296273bec81883171f892c3673883171cb915ce36195810ae65b0a4bdc4371d7918ae4bd834b078d0fe61fc862b075508de1c78b130d3a08dc575952b01720e148178c2d161a30c437186e12d552c4e1738c34961f1ad45a742e78b1e)) (q (ReplayFast.packedGroup 6 0x71c73f80c9039a015c02341cd839a08760098e0e839b01cc7718071202206f4789810700c240341b087eb10a6071c73f808b009a004c0e640c980e63b8c0389011037a3c4c0838061201a0d843f58853038e39fc045804d002603240e6c41f088a10f421b8ff71ffe00fc1e68405002e181c810815983ee08f2064c071202216e407e80731dc606f4789810700c240341b087e709d211ac0e5406180e240440de81c7002605bc0c8806101fa503c041406180e240440de81c70322004c03080591c1d01860389011038e401c59b80731dc606f473f8fff0fae0184211829d045901c60098071201a05bc0648e7f00324d4a064c071201a01cc77180130192145c7ff80590872383a064c0bd019201c480681590323110c21f84390fad05660098e0f019201cc7718f13020e01c480680591ffe127c0c887eb043a3f740ac926c83231f54429947729623184720900701da3fda0acc07300b216541e880c91e26591c2b689cb21821dc450540c98ff206e473f80c9200e126c59b8071201a05bc0398ee30026052c0818a2d1ffe016421c882b28963904a3b87d30fd252d409640c983763fc40dc8e7f00e240340b7859500e63b8c00980fd088620ac93980831ffe3eac28b82d1063224ec2a3892c80e301c4789819703e20322038c0731dc6144c2ca810706c21f9c3ed87f3032201c472040c983763fc40dc8e7f00e63b8c289854b0b2a004c75681030b9e401c07e8147010649cc57180479f560b4449d4013802601cc0234013864e004c80680c91e2606ec0ea8f470ba24042009c0131aee14b40ac80479dc603247898047068606ec0cb830d25963ab20acc0131aee1494808807d1e8e174c1b340c9a58a011c1a1900d01923b8c0398f470ba208ba064c0c908d6011c80681590bae3d1a0acc10702ba072c3f3812d1952144c0ac41cb8f8a1f6c3f981911c8252fc73f81c700e106460d193351d5905660e68ff08193032495a80c91e8e004c03c808102b213a491e41599e8e129c91e40c9808e01cc2008ee3019239fc0e381c51fe232a43f387db0fe601c472081a32a5e3ab2038c40102e601c2064c04700e63b8c0a784010686091403c8081011603247208159202207247f8830d19523acc3f387eb09261f1467884e9297e131c803415980e63b8c03c8081226215b480381cb1a2503260398ee3029e0d0c0d18ead2596332c186856d0399004e0238fff03223c4c0ac8f4700e63b8c083821d0fce1fcc0098e410192071c0e48e7f1fe2022c0d388591fcd03267ff81911e2605647a3804700e63b8c083821d002639043f387f3202215b406481c51fe2069c0bd835d1fcd004e0238fff02b23d1c0c88f1300e63b8c0a78013202202460448d8a802700e40238fff02b23d1c0c88f1300e63b8c083821d0fd61f540488343048a071c0e48e7f061a036498994b10026124c8039463201908760398ee3029e32a40968ff10a2e07360e4901082b3073472080e10072064402381591e2602447ff824500fa01e40358081043a39fc2ec900709d213bc249931329fa1f4c7fb936f202638e49b6421d839a39040c88f130112011c0ac8fff043a3b8c6c583b9202207747f8421d808e07ac1a1822a839b0734771804703d6099a0e6c04702b2064478980911ffe08740e68ccc843b064404880812caa4d4491e41cd825201441228079010249f4817951308f60ca47fb8e7f007e108410e910d0b061fdc3e54191808e0d0c7ff81cd1dc6053c197819086cf5014803432f9dc606640dc81bb037a390473f830d2022127c28b8714864f011c1a182a4839b011c1a180730399024604880731e8e011c133c3430b9a08be5e090108457075c15240919ffe02447a3815b008e0d0c2358ee3029e3d1c0c88f13043a39fc0ee82a4843b3b8c12280db043a079c63f831b0fce124c91e85810f8a28c44118ff70c22390210ecee30a1a14546bb900c8323011c1a1936b065e4042048c0471dc6053c7ff8343012239fc0c88f13037606f418690110a2e127c09887eb0faa51dc3644191812239fc771846b1ffe011c083808b019207247f88ca90fce1f143f994bf10b225dc72040c99cfe022c0238ee3029e1442048c0471dc6053c2358fff0686071c0e281b920220c347898517020e04c43f387f30b96401c0388e4101da3fdca1e81a31d5901c67898089019101867ff9155092e071c80840479fba011c7a3923d1fba09b40308071008e3d1c1328f8f007a01e4040807d09163eac027824501da3fdc880809126a244cc23584850d8a250c9f48e7f01b60644a72841707960f8c2eb8803201a1edc296814d1dc506468098fff20420f34319888707c502467ee826504da018407691011fee01c40238f47202601e4040807d09163eac249809109de11ac0c88fff079a4a14a2841919fba01840768079008e3d1c04890e302b717348084091892609941368ff700e23e3c01e8079010201f42458fab009e404c12292130d7a4f0c048847b06523c4c73f93130fa621143dd9451029a056c7ff8ee3066a4032076c61127761af40764071a02610c42168427200e3fdc7ff861127760f3c10e40619fba011c7a382651f1e00f403c808100fa122c7d5804f04da404c720807100c2064480881db03aa07747718f131cfe08ac2188433085a109c803900d1fee3ffc29282b88457) (ReplayFast.packedGroup 6 0x68c0cb8e411e260224058856d0b0640442b0850d025a1f9c3e290ff014e39fc7d08ece8163004c0148f47034639040cb8f13011210040398ee3029e05bc99d81790a1a1fdc47687c91fee5214025400580523d1c0398ee3029e110c21f8447087210048038ff720263ffc2398259136a3ab40d181971c823c4c0588004819300a47a380731dc63f740a780291e8e05bc00981a5034e4644a048ead1c8210040cd90071cfe1ed478980b18b021aba038d0db11d1012e8c89006808f390407a90d8805f24c42b44029a47a175c80684430b9a40440098fa11cfe00bc75680291c82021c00b8f13289a3b8c0708047014e1f1c3f4949b113d011e0148e410bae4034009846b08fa197c7fb927d2be900be2eb93f3201900a60ad80171e26067475685d7201a06840f5923d088603b48c1804724da473200bc071005e05cc2eb900d03d6005c72081ad221e3b8c083804b0112519c3e187f10b0205e200bc02f0bae403400b927d205e02c4afa91832ae600a4a3280ba816348c40d4918301da48f200bc0c91cfe022c08a8071005e05cc2eb900d00260aa4103865f159215ac79980b109fe13f4ab58ac5006a3b8c0fb8107063634443e584930fee51cc7ff83fb0b1e241400b40c980264ffa038c01300e100be009802f00e3038406d8e4127fe39fa017c5d7201a00bc0b585d700e24032025c8e31fed00be756810526aa1f643e787e50fe200ba023c5d7201a143429493491dc500be2eb900d002648f42e690111f4239fc04580c31afa05dc0bc8493071a0d6c2b58ff1074e1704187852900c23b8a00cccbd2625004e02580471e8e48f4023802f1cfe004c00c8171054a00bc73f80471e8e07740ad402f808e3d1c0178f13019207540ad40c98096011c7a382a502e201c6a02923c8097011c6d7402f80e2012c35b80471e8e051c0a98ee302e602f40f081630322041c1c480c90116036c00992811fba00bc3e58177239a07343f387c5035243fc720402f808e3d1c00987f50fee1fa40f3822d1f5608ec922802f1f1e55cc19f85512019073603082fd045a0efc89791f90df5012e0238f47028e054c7718173017a07840b181910b2a041c0a683890192022c06d804b18fe4c4ca4c8d1109ea1f4c3e887430fd21fcc0bb822f05fa3f7411683bf068a3eac13392451f1d06460a680db061e0e9403094990fce124c0e6416382e602f4023815303c2165477181071e8e05340a38389019201c4045850d0b5e16ec2dc81e718fe0c6c3f387f302ee0d6c1d4821d0222114c35b850d008e3d1c111816302d606442b4422390b63e2458b421d808e3d1c06495731b41058e80688b30bb65aa20a9c0471e8e08f40a3c0c902e602f4023910f03bd03260648ee31d5a04140238f4700e2054c0ed90110ba61744803900d028e4e720a9c04700263fc415282d102c62d7c7d540c99d5a04140238f470116036c11587d30fea030c0bb817902a61f9c3ed80c882a701c413b86b702e602f4023812903be0e240828f4702a600ec04580db0096079c030874305fa35943ef821d225e20a440d83bf278d087628684930446089c8868017083e0fdc1e584151ffd01c60238f471afa1f4c3ee80711dc6053410e93591d5908761188fdd008e3d1c6be87d10f8a08741df8fe7056e0a447c780711dc61f4c3f480610622079c3a18173017a077c1c481e10b2a041c0a687f30116036c02587cb02ee13d413342b78ca20a2c15b93f91c81099e28687fd007a222c3dd835f0aa220cc806886911da14642108ff68463011c7a38d7d0fa61fa40388ee304620182038c21d008e01c45b182a4845b0c5c030421d808e3d1c10e8fab045a3f7418983171fe23b8c11ec1db02b508b60238f471afa08741168231861e08be0099280845b1f4c115c7dd008e3d1c6b28eac843b011c7a38d7d0fa61fa40308ee3043a04144f8421d808e3d1c6be87d10fe6022c3e981790fd2018477187dd221e3ab4064c58126a901c60ed9011008e4daa030c14d266d011e0398ee300e240440de81c703923c4c73f8ff1011601847d58319008e1f4c3e887e90fe6502c7568859034a3f9a023c0731dc601c480881c7037a3c4c0e48ff1008e01847d580c9201a05bc73f82d10a1a509459b946d200d032618c8e7f05a214340a8851516f63ffc3f687eb10161f54a12805d166e08c480386072a15018602b80712022071c73f81bd1e26004c030900d019208f4303821d088610fc21c822a819301848068057008e14340398ee300e240440de8f13020e071c73f81c9009a004c01981f7050a07f47c7803d019208e4b628fff1c1e022c221843f200e3fdca5883cd24ad0326038901103923fc400980c9048108ae7ff90071fee0f3427b406180e240440de8f1300e63b8c08381c91fe2004c0a880610fd632a40958fdd061e08ec95b8285019346b41724061808e14340398ee30a2a3ffc030901302a201c480881bd1e26041c0e48ff1038e39fc00987d50396032421b9007166e50bc7c781fd04564912064c107039206f4064823b04570c3cb7c812b0fce07363f985bf0ad61f2a0e5ce7f0926129c9898b37200d03260198285083246b411c82e480c310ec7b786151ddd011e0389011037a3c4c0398ee3020e018480683610fce011c80381c71cfe1fac3ea808b166e030c26481ca808f01c480881c91fe2))) (q (q (ReplayFast.packedGroup 6 0x130c0e29471063233021b3c35120123f5c69885830b2e2fca120c55f0b7a34940cd88db0d86124c3b1867508c6090438b84a506cd0e9e18c8ce1198248d480543678d8a0bc4566833f08ee07cc89a83458b9238f473d94fd1fe90cfe1a88fd71cf238ec6988583267109062de86c50622236c1a8855f1a4a0bc40cd81ff067e257c0e281c11d4612ec040843b086a45a4120834516262b341b1c5c920010d162678ce1246a1754805433f8d8a0c4451285bd1a4a066c0ff88db28e21b14178855f0632330491a90090b96400218cc4cf0cfe1b1418c832f0c1a2f9437e8b1a865f1b1437e8ad12b362dba18cc6c505e2157c7ab8319175a2e943bb91c886331b147ab84cf0cfe1aac366889310320e442c18888847743ac54b419b8d8a0bc42de86c506221a7422b822b03fe08ec3a387050632157c38785770ee21e243bb877911b60d1c1a88a8d1fae40d40cd8bab0ada3c5218cc8db03fe1b14115823b05e20d1c16f8391000a1e241a88fd0847707fc11587370d8616f48b6944307120c641a3959b065e08ec45890ab17b90cbeacd8b46863316f4361916d11b62b8215ac27b15a108263c9870523dd07fe46d82b517a207fc15a85bd11b6349415082090b06317437e8c58841331dc37e8c6283ff0ad418881ff06320d1419f96110b7a236c150832f043a0822197c55f12fa0cba1a2c5bd061a431c1c280b921d61c146b69443038a07440d8433f856a236c63296110b0231d2197cbd317960cbc2a98bc8865f0bc41a883271ea2165c55f9008864f19047eb8625206d0c66af783a311b658446198581178d07fe36182b506221a743b184570cc2236c86882b50d86584c46d81ff017208220ffc2b506221b0cb0984570b7a236c0ff84c30d3a123c2808d8704132f4c5e88f3f178e2b7c392855922a107fe46d86c3056a0c4434e876308ae19845d485bd056e1d1ca4080cd03ae0c6426c84a90a920f44a81871b1bc213ec27c880f03fe52f41044319856a0c4434e9592856b0c642de88db064e0cbc135879d17a909ae90c84570d861d8cacf9213248e09ac98882b510cd0cbe19796b3065e1c3c25b8ccc865f16f418c88db2216317c2c68c68864f16f494b879d0632236c5ea431991b6163c5e343118552079446d85e90552163c60d42a588ae0a92154c5bd05510c3605c8ea8856f014c02c89011ada38ba152c6a10cc108ee139868105be2074206823a84cf15fc2cb8caa83cb1b0cb0983a30b7a236caf0818304ce078c0f28f6d035a0ca47a184db0bd656c2133d3970e220e8c0c1836d08d2069c7a1960d199908ee3588be4845b08b41ba836904ce260c68c82a5030a08ecb2a84e685671aec29b419183220ea211dc22d06d24a9c11d8bfe85531e94150422d8b220de468c895506d20dd41168bd9054b088c148c5b32c1d09de6ed8c5284cf08b411d8591045908ee2c68c1e845b0da434a822f06ea08f45ff845b01724a9c11d822c847b163c7b5423b8db23fa2118ce3f17fd08be4c1837912a908b668381851a3108ae52b8227983a158c88c8c4f0396164c60e81850dde116c4424223a54e54ec21e80b926d2362443a80ce843b0e0c3d241cb83963072103c56f06c5072e0e58562839b20d446686568397295c0e58c4f0f3e584446241cb83961e746288a57222e25fc4138be9071e588c613859f0e761e044658869030a595460786b32d5e42ec38d870f183a0dd41c28b530c8645c433c8af10a1e22d40948d2f17a5072e3d1912317fa584452b41178d4e1a0417182750cba0ddc08b88931acd0636171816f85e200120b1d4c3232245347dc40c78e9e031c383415b835e06cc0a9c0f503e9051e41c902a823b190455e8a9e82271d8434886c68193188c6d140b182264aaa025c04b1d060246034806b06b101ce59f80048097015c02a8e5d161a02c402580731cb1012e0648e1f007201647458069012239ac08e804b084e109474b949d1d25012e058805700aa39c472e814f0096041c1df8e5f033e3a12048ce1f0162015c02a8b0d1cba053c02c8e8b00d206940cb8e851cbe385404881071d2a04bc3f387f3077a21640028f911d0d03260d181a9019239aa076c3bd000903261df8e848163015472e80591d1614540c68e92815b07244b8408585ee0012039d301095d012e12583171afd011e36c82b280534eec35e9350802714544c7400580523d1c0398ee3000a40340a88401008e3ab40259011016214547ff850500263c4c0cc877d1c8202b473f87b5200d004e0148f4700e63b8c002900d02a210040238ead0a0a048c3ec87f10f9e02c428a8fff0a1a012c8088013019217042b581790f960214b338e7e819312d40e540b1808e3ab40148f47000a40340398ab51dc5012e0238ead000a40340148f4700e63b8c2898ab4808f00a47a3801302ce011c02540ad80523d1c07e80731dc6143428a8fff086e129c15c90f32851011e00285d5201900160148f4702de004c8c8800500523d1c0098047200e172c8088479015a14940588e7f22aa4ce2058c0291e8e004ca0440ad80523d1c002801328564362053d1ad1f6100167ee80c900523d1c0b780731dc6004c0028ead17024b2c3ff87df061e3eac3e480a7200e02b465d8e40815b028c05692450285029e0148f4700264642002c0291e8e10047ee800500e63b8c0a7816f0026) (ReplayFast.packedGroup 6 0x1e8c4e3806900b2015c02a806d0ad2274c2a087310ab21c944e4859f1f9241ec964898b041a27348d08609270d0c2602c805500d201b42b4854100a61684a6c826b056b27942a989da84d715642a689f684cf01a402b805500d65c3c1ac9678847717148b285c2841b016402b86b92a2d0216362806700d60b7c04242018d524452066c1b10c7206d2064c2f115ba001204ac32903ca01142de800f03fe236c36187930f32491c3878389096e025411580c90b2238fa064c34701922e9c5d785530b2e423c7b1903a81930d1c11d827b1a660bf43a080c91101025604a80cd068e2d5411d820d040108ee5f28ca7195a08a42cb96cc841b36142c18d588403339c6c28c88819b02542c88bf30b0a0f546424095965a33a42c18d5c808b5824007c1ff0b7a1b0c3b1804508ae003c90c84db0ce208043ce81e50a4202541c38369040a03340e28ef7062908161a3822a819b406480b85d31e910256022800f0b7a486406687630d863664238869304021e740f284b30066236c8e59141012a1e32100c00f008a16f494b826a812b2b543698324801f0c44512800f189207fc46d8347012a0dd439b820529020e245b28201078a20fc41e8863216a42ac9048c98840b003c0ff88db0abe352411d8c48812b025400785bd062231240ff804511b61b0cb09834704020bc415b84570ec61a743308d992d020d444be87091fb201bc45185cd0b92172c14486411e6a3f5c7ea8205041a315c6ff423b85e208041a383511fad025618880450b7a157c0078d492d1e07fc46d83510bce309481a404583fe16f411d800f06120dd45fb8c49068e0bc415a804511b60cccaf783a304ce0ddc04a42679892328c2a982671fb23d8c80443338b7a08ec184837517ee0bc4022800503fe16f411d800f06120dd45fb8c49068e011419983a3067e47b469286fd19310cfe56b8b050e822ce2199c23b0b7a0c241ba8bf705e2003c62482b5008a07fc6928a250dfa32641c583771fda2c9c2cb8b3086130ccc184823b001e28945f34333861216f411d804503fe236c361879d22164a5c3cc872f074608ac1a38be5071200141e290d52b1620fc93188631f6e42ac1148b6e861308ac0ff838b008a0d1c13d91ed078a20f485a920915a10ad611d8045001e07fc923879d18925a3437e82b50476491c3ce968d001e312437e86c32c26326215ad1ed163908ee0ff81e5065e08ec9988379068908ee0ff832f0716011411d82b5219a20ec1e2834711890ad68fd9209056908ee11d832f008a07fc184853f19990c2619f91ed061108ee19785bd03ca01140ff823b252e0ccc99888c506132eec1848d68866716f411d929703fe0cbc1c58045068e0ccc1b183d506ca2fca1b1c1ff008a0cbc2de823b252e0d1c19991ed067f2b6c1848b3c86670de41bb8adb0e822cf211dc1ff065e0e2c17e81e5008a236c199834704f647b411d833f06f22c8219fc365078a2b6c41e90b50edd0cce0ff832f071616f40f280452662190c8d590cd10760f240f5855f074e0fc44af432f83ca07fc46d832f06c60ccc19783630e4207fc1a3833f03ca0114a40838906ce2db49588afc86cf0d1c1b2837d0b162c0a1b2c3c522e6429a1b1c32f03ca0d8a19fc32f03ca0cfc1b1c591190d0cfeb46832f03ca07fc46d833386661c840ff834703ca2c049588b7086671c841b2855325b622ac3d78d83214e08ea197c1e52dbd08ee4df8bf2808b0cbc0f288db06ce0f3c1b183cf06ce0cfc19781e503fe01145838afd214e22fc43196b715fd01161e78367067e07fc11d8bf316520114569423b879e0d9c19f832f03ca08ec0ff82b52a662bb4b1e90b30666162c41642b5856a2b621e7c367067e0cbc0f281ff0d160b641e791fb106e230ca1f859117050f3e0ff8b770e6e0d1c6c188bf10c642ac5b74367865e079446d836705b22da45dd4367865e07940ff8b09168609ec590436586fa0d8e2c889be867f0cbc0f29331065e079419f837d06f2164457e433f865e07fc0f2833f16120d1613d8c82867f0ddc16c8b7886672c0c5978ec716650cbe11d83298f3a16f488587050d221dc211dc311001e07fc46d8a25040331245b282d9160a025613d8b1c801f07fc361823b248e5a34b09800f24720b7c197400f8d8a08ec178819b0b7a1b0c3b1800f0652080404a96fd29fe1c5c74e409586521b1420491c52a020254a3283a684030ca40f980952a023d14a3d41d1a00a402c2e7900e801f16f4362823b056e0bc43a394810336074438d800f03e607140e08543258a37fa0e8c6c504760bc4a40968d033616f446d8763001e07c40f981c503823d6c0e894471e8a540a0e8c49309760804a468345067d003e36283a7258a519400794471bbe06c40b581d11b610c661b28cd284830d8c801423b8b7a1b0c120823b06661b14178855f0336236c2f983670baa1724801423b848208ecaf785bd0abe07144af42418d8a08ec0cd824101e60c621d3c477201217347a043198b7a1b1446d819b0476090407c80fd0abe1b1417884931a4a2b3423b833e848313bc36d897a8477157c0cd86c5062216f40ff88db0d860bc46928a25048208ec18c84bf097245a4320895f038a0e9ca3843198b7a34940cd8acd0d8a16f469282f10abe066c46d83670d8616f4362819b062209045128d2505e207fc46d84771e8a)) (q (ReplayFast.packedGroup 6 0x246029804b00d20164035806d041a1ae450983550aca0bf410c9086801b016483c80530096015c035806d0c8e4234097854e8017004c029804b0712015c02a806b00da0ca48bb88cd119623243bf886300160244115800d141e02fc24c8efd1f8e0c5c4cd820d0c8e047450d40bf80b2015c02a91971136266c1068a1a801b1cc43d788790d661d6c009805300960e2402c805700aa01ac03680bf001a188c3238ed3041a1ae45098219093210bc7018fc3232e092c4c988d50d06084210cc05900ae015483c8efd1f8e1454691400d8d661d6c029804b00b2015c934861d12e628242ef8683001a084483c8fc7093a0d4c16789408423014c025805900ae012402a80df0932125477c8fc3232e0d4c0a782cf255d02fe390877f0eb6004c029804b00b2015c024805500d601b430383f924b2191c550814f023a235c05f812f20f2037c24a91930f721f1c3e98801043208443b542198026014c025805920f2037c02b8fc30de21784012828b041e22bc992846f1c99084602c8057004a01ac34c821915da555414688ae825f12643048fc6817f02fc1d5411d8c4e226c05fc499211902461c4917711921ebc46588630d66014c025806900b201ac17e8091144602fc50c820d06ad02fe50687270d0601a4035806d0c0e1ce432386f124c65b944d5839f120502461c4806900b2015c39880910e420dec31186f10cca187416b92631b2e0c7c6c18379017e499c4d3839f11f502fe48e8be52cbe4a5408e409180b2015c507837124ce188c30e8a1a8017260c009937912ea004c029804b00b2002c05f809105f902fe009805300b23cbc48181c9250e1ce4359838900ce01ac1df83c3000a0bbc05f9161222502fe34489c1254e0c22005c38922ee232c43188cd0efe004c029804b00ce01ac390800b042204bc05f82ef0c46001416588a484231acc1bd8623017d04be009925907120fe439c93790bda014c0258055017e188c43f83ab1da6229424c83fd02ba3bf418b82111f36525c837812f108e16441f1412f8fca1f047e5812e842308449a28d80817f019c03582ef0de1002e1c491771196218c466801300a6012c034805900d6002c1ac80bf05fb40cc24c902c817f016402b86230ea2503c892400b80260fe439087390bc21dfc3598053009601543aa887f07563b4c452834324b2057424c854b1dfa0c5c005805700aa24ec1b18f791259002e145801300a6012c02b804900aa02fc167800b1b4a21c47cd8491055a393a08ec9fb0b1626f2009c11d0ed2004c3cf407186064852009c01305fa16d402c805319fa01c2192c05900a612f42e042fd823a0bf4184c58514010bf6009811d064a01c42dd878f0122436c648859500ae0154390839b1db60d1c17e91b5061224d4958891686130c241c8892a85fb436c1cd833f05fa16144d2439b8b0a264219fc7210eb2015c02a83471db60cfc4cf89cb29be272219fc30907162f944d2851f134501c63c78091120623c402b805500e20d1c76d83090722237a192c11d0ed21e9400985bd1a960c56477858b11f10476009822b023a1e7c19f8a0a823b004c08e83251a160c521b3ca07134a0e6c49f43158f3a01a4036856906ce0b943ce859506290d9e1c1833306c60db41b2c18311cd0d8e02c80550e223d62199d2a100b2014c2e185bf2abe19d4b414325802604743ce859507120c9418a961511cd0c564b183330e621e044658863062a42aa199d5e513390c96473811d00260c940118069024e07240ea81ae864b0e243ce86910ec21654034806700ae008c012802700aa01ac036876d070a049c10b835911ce07240ea81ad24f6352c19285bf08b65abc243871b0e1e52f419e862306ca258a192c06b00d20d64036856900ae0084013805506660ea208ec013064a1e8c4bc940f00d2019c035806d23ea324401383eb24a20d8c2da81f502390d8e1b186fd0b0626ca1a2c34513d10d9658a89af04f626721b1c9dd0b1a26e2192c7a30d3a25e4648832500d601a41ac80670046009c0368127091a0fbc05c919505f2243c02b80551f4e13344ad433f8b6a241a199cf790e36031a192c02500d61cb4a959560862b0d1c4a8430980b2014c80f84991d010856390872513cd004e02980590976004c478805300b212ec009831513aa0c24034805500da0c944e482150b0a272cb088185138e15844d8854d21063a447918eff09a2344210ac597042a272a009c309062a016402a8333067e004c2ce940f0a8227ac10ad6111bed004e029805900aa08541848333062a0cfc034805700d6503cab1854129b20d5c2ea90751626004a19fc05900a623e464788f50b3a503c29d94d88667166402c80530666503ca6c43338666016402a854b0a8209ac4ed433380b2014ca0794d90a9a154c4f24309862a0cfc2c283330612289a19fc315067e2814473960f1bed0d164d084eb13190cfe2c788e713ba583c6dd433380a6016425d832993aa163c4e3432580d201b42b48ae2862b0c54192879d130d0c96192805300b212ec4ad43258f4625e4192806900d601b4648805900ae014c02a84cd082615a44f0854104d65362192c06900ce01ac03691f50b3a16641948333064a27dc6478a00866727cc64789fc864b13343148324865332444f78c8f13f50c9602c805320ee127c74643158ef6014c02c84bb0612) (q (ReplayFast.packedGroup 6 0x214033806b006e0bdc4998005254e243a01bc013000625e40428037126a24042d988de806f00dc1458013000625e433f808500a6012c034805900ae01ac79782cf0422113426585951c1a41e403295b50c4618244a0861f125a0c5c1ab82fc80cb1a9c3ad889511260d4c850808d03f64e8cb6991a104660e3c403827c806f004c001897900ce01ac17c8036809301248178a268093019c03582f9124e0b8c002404385b2251200bc0431295002e0018013002e002c024809113a10126150807100ca0122038c5b70b7623c2032c06900ce07d42dd855f00d2019c0fa805900aa02b42de8ef320be478c83340498abe156c02485bd00e1010e50d82291335005e00980030086002c02c8053009602fc02c80531e5e324400b8a15135223fc2dd83a500ca27ca00bc05300b23cbc0569287059e0844266804900b241e4029804b00ce01ac0ea85bb1e42157c17b801723c2421a038c085126901964a287b3132d010e0328043001a002c0388219044a04bc8a58934843301a402b805500d646d410c834f121e3b7a112cc9111fa0194021800b00ae4b02038c0650086002c6488057142a4b044a24065874623fc1d18049810a237a021c00d132e0214496400d8e920e84038400b80ae01541c4800d0016010c1c889970e9224a2021c00b07123244035806d0c92342c1c88c9100ae014c4cc8065132900de4878004801725244a2812f126a32440058940801b324402c805300d601b400687690086192401b8945128218a40259081211a126446f8311126900de0358c9100da010c3248053009200dc02582d1042101261c689a8808725241c689aa801b00340218048801b0034648802300420094013806b00da19241128037139e024648085bd11fd00de64880370c52273404888fc844b24d4097c9010d8616c42db85bd064a24fc08ec9370b0e24ca01bc38900ae014c01b40918b7a2402032c629006d00360068049925e02144d4400d801a010e1c68948801b010c0068c910092002e035806d0c92002a024d02f1435010e0358c9100da192403382f3001a002c4a0891d05b60012006c38d1289002e02c80530c52010c02540038026002c006800300920194235809123e645d43a4812f044a16c408e4225931624d41cb899e825f47cc388806b192201b435d84d525da23da048c06900ce0164029806b00da04bc35e90a3012208644c089088433019c03591b505dd02460298059025e5a0c230858b06cd0196024800d00ca0244097c9d7072a24d2048cd4b138a0e5449940658016004c8ba80651a9616f44774065801a256a024c00b0026418c02c905f0846014c02580df00ae3f0402a8ef3000600343628049004a01acb4c8ebb0076052c2c884d710c2217c12482470f8a00147cb94bf042e0ab47244003801a002c362801300d2016402b80490046009c029805500da012c001809124fa049c90b83ef1d4e04bc77990631f82417c75d8f9720b2037c2118103029607e412383cd0f7a01943db88610f56212423683df08ea02342019525142104be0018091051a0e5402c8053126a237c10c89011d3a0cca001c12f13aa014c02c847f0096418c06f805920be015c7e080551de6252c16b899b041a436c50d82250006525483342d780ae3f0402a8ef300d201ac1878357240d0a36034806700d601b44a68391071a26744d79615121104be4a58391072a289c1468906801b0164009800b00a6012c05f821105a204bc006894a859f014c025805900aa0b3a097c00b002604ba167d6c11df104be10880530096016405f82d1025d08664a6838f125d04be2c78936817f418c24c905e812349f4035806d1922191c6cd400b8026002c02c80530b2a3cbc25d89d30b2a01a402c805500da271c2b485590a823c0483e85171391002e009806b00da002c048812f0432324405f89d51b3649f432340bf801602440978219002600344838a232c2e02fc4cd428dac2e266a10cca27001a275a10acbe529ce2622108c0530096016402b8fc309323f1a097c00b025e01a4033806b00da242402c801300a6002c048812f13ae3cbc0e482110b5e16145034211802601a403685671c0904be048801300b201540978c8f0422272410a85b520fe4b44562908e842b23c4108cc8f192201a402c805300da3cbc2da8567120623d447e83ff249504be0098769025e22644b4412f80260244097821113a6272c39088f12c2e0e8c4c594df133d0846009809100d6014c025806900b20844b0b835705fa08141cd421180b2014c2e08f2e817f014c025806900b201ac1878357017d04be47a805900a627244fb804b00d201acb0b8357073602fe1a382fc8123002c009805900a624046a5968308c2024405f811d8b7a0c5205fcd4b138a162c503409180a60164b41846108fe24046a5806b00da024493e8bbd1922191a048ca270b7a241a005c01300160e246a5805300b211fc311968308c2024405f8a230b22270205fd2f30e62085446588630ea602fc2ac89b30b16277205fc9c3140a161c4f3409180a6016423f86bd13b2015c035806d24fa191c31087050ee1002e005895b001b004c93e921700da009c1f7802300d2049c029804b00b2015c0248055001a037c24c8e331df23f0c8368f990296040c21482470f7a141c2b4907c801b0244013806d07de485c837800d1f35) (ReplayFast.packedGroup 6 0x26a112c2d905a9088e16f8004831b1b140c6421d86fe0162001c003044503fe00180fe8227000c089421980060a0a10ac0031b1d08460019102841b000c6e74149800605220fdc0031c71058e001834c825f000c61e40938006024a090c0030e39047600182ec81cf000c15340ad8006183a04ac0030ff502460018120811b000c489408580061ea2041c0031c1d01c6001882680db000c6fc406b80060c1a034c0030661019e00194da80cb000c1634059800637ba02bc003128d01560018dea80a7000c6f3404b80063782021c0031bad00de0018890806b000c6e9402780063732012c0031b91008e0018dc28043000c01a401b8006020a00bc3c11a064002009c58f14c5003622d8660801719ec32a40038042002c009877b00060d6c1d4400392c600840118069002e049c006800b0006009c036895507020e0caf58915035e1dd41f780ad003624ac7de896d05b215a42cd95868043003400b90c312aa00840058017001a01a4011812709d600941c2822702b5009600584eb1242002c3bd800323f60ddcb4588370d461ab446891a90b2a1f8400d8aad142623f2010c01312a1006e033806d2a3257442744013801a005c01080690006464400d896500161ab43bd806900ae008c02a8127035e06b41ba838513fe546445c90bd0b2a352c38d870f19f60cf41c483430026365a00dc0030042006c47e40218006006c4ba80172c2a00340298055006e078402180172c2a0034b4a805300aa0784034806b06b2008402c940f0095008600b8053001a01540f086910ec2000c03480230042009425184ab0cc20a241c28127035d01663b0800b0ef6000c0338021004a01b427485bf2176116c982838505122012025c05706c6476a021c7610006019c010802500da13bc276869d08ae12ac330886f05120e140d840378006006c005806700da342c056803709de53343bd805900ae01ac03687a30c9225b42cd8a94806f02b41c481eb0016000c262806700b20154036803709d253344b6859b1f121ec42ee85810a96150415a4037802e000c69284db12da002c7c487b10b36000c262805900aa17742c1854b0a8207b200dc06700b2015c0369517041a006a00bc0171305006e36084ec802f163c4b1400d801a0d944aa4013921e010c48f400d801a260c2c288e7030a25b2006c00d00161dec0018069004a01ac03690c7205e0e1434f952b0e1650842b48d4f06b2099c37386d505864d8c4db8199151a175c1d9400d80161dec00b801b001a1e8c34e800300ce009c036927d24620fbc447400d802e006c34e817300160e3c009883711a21dec034805900ae009c02a806b00da352c1ac800d24fa1dc491883ef0e0a1c2c4fa81a11b2645244ad8621067a33742d4401b82e6002c1c78013106e234400b835b0ef6000c034806700ae0154035806d09d238bc35e869106b2459c00687710e0a1c2c4fa81ed213a0cf42c68344801b002c1c79167000600344ba4017801605cc00b8585006e002c0b9858f003500de46e81851235006e1bc838f0d164a8c41b88c3287e279200bc38f12460ddc9518b6b106e287446891671436083451184eb1335004e9518914801b016402b86e10c39002e4c3800b001a004c3b1800300ce014c035806d09de13b415b846b09261b0c3c785bd11be0bdc43788ff11d60b7c1c68e35267239d2009cc910f3a005c009940f0096006cab18071045e08140328037135a361450d403780d601a41ac8057006e08544d189a50b2e3eca01bc585006d006e00b8003281e012c009806b00d20d643ce86e70f1e342c00d80718736266a00dc05300ae08140328391003501964a5892f12920f5449d404b8b762b8a00bc79d002e323c50540178f3a282c035806906b2000c033805900ae014c02a806d19fa13a422d80170e920cf486d871b0f1e15da00bc79d002d004e001806700b2014c0368cfd2c2213a2006c00b00261e744c1801300061b9c033805900a601b4006917b2bc213a467e8314801b004c3ce835b0006019c036800d09d20cbc473400d801a07ac473805300aa060caba400d8006004c006806b00d20d3c373804b00d2019c02b805300aa01b464796110ace07d429d80e6809716144b6401380d6019c001806d09de13b4361867705e60adc2de85b70f1e0034648806900ce07d4035834f00da159c10e87a52d021c7c009826b151901267dd8317203900de6988784802f241c48188e911ea0f54475401393c224644f289e32b522632005c00b0006019c02c805300da005c9238cfd002613bc15b85bd14163244034806700ae0154035806d205e49f48f782f90ad20d64382870b067a23fc29d8fa5064d004e02c8053002e33f4361801319221d8c001806900ce008c035806d09b60254483902f24fa1a4400f8811024e058c1c18ee50359005e009800300ce01b4276803713aa241c6488a1b00b2015cb0b889913f20ffc00b8fc2806f000c033806d09da1aec2748c9100d640bc93e864705de2eca009c7690b1e282c6fb961111e5002e4ac80030016004c26d89c50b1a27a2009c01300922882009c58f13d1002e001806900ce01ac03684ed09d21a4c484845b030a1bbc4f4858f144d000e0098003001625e4042894d006e004c0018979010a019c03582f7127e0014487811d00da02e42c292bb129500de009800312f2))))) (q (q (q (ReplayFast.packedGroup 6 0x832012d4c31be9001e0e88385003e005c06781cb03a20e143b0879d00d6001c040807905d658ec2748025075a2e64175818701ce54d2012c07900fa431c382870b1e09001e0e881cb019e005c012802b218e02d4035879d070a1a7c382870b013e02741a0833b1e0a026c98a820d035e3cf4063800721660a8c5c340c7a3fa59f42e2409f8f3a0e14038957d14722a2c0cc820d1e7a26142588d6e813b1e741d6402b83a2072c067879d0055026e6588e092c75021687c82c480570e1434f970f2a561c14385802b06760cf41d69107241900ae4a7802a80d71e741c280b92d0203fc382870b075a0cec4a78faf00574c540da4025804a15a4a02843f253657740128569258a157c205879d1e6201ac1d640258abe1d3c3ce838502e20094019802b04fe0c142ae833d03fa0eb443d806b80e2015e5438a4a804b05ac0b8807f25665194962855f0f3a0e140da80b900ae13a4973806b030e0094545406b875a3cc202bc55f015e012c05c874f28ca4b1434f87610dda22ec02b83ad1e62157420894d680af01c40c38a39010a009404f4017819e072c0e883850d3e089c3ce86e3002e157c962949d02ca1d3c0b8806b00ae2e4a035c27f060a56f415f4057815e02e42af874f0096015c035870b218d02162a485c50ce6044a035c3850d3e1d842f7833d0e5a4d6c29e966126c60f6202bc55d0042061c1d6401783a2089c371879d019e072c02b8017010a01ac1c2952b041a530c0cc82c2810b28e41c2970f0e0a1c2cae3406b8e9e0e14b87952b0e165b844c240178dc61b843ce8385129e386498d8085035e253c70c931b010a04841c2869f002e0afcb87952b12be50d411d945c802f1a7c3b0809d129e386498d808502420e1433a8281211206541d6809b00d6046c0ad872d0232031c3098cdd0b860aec29d80171ef9056e1c2945d0e9a0d04106853d0a8904861c2869f218e1c14384872d035e257c106945d0312001c2a284110431015eac781d1044e1b8c370879d019e072c1c2869f024201c486392a70e0a1c24385872d2cc20eb419c91070a7a4d8c15f83d90afa09fc02b4121a21e089c0e583850d3e1d8411b8121059e05840ad42cf83961d8434f8227221e08dc0908385035d08de0e886e30dc21e740e583850ec228e407f9535173206643b38d710d9e0ef475782ed1829089e0e88385003d033e113877b039607441c283af046e0b3c05c8d872d02582407f87050e12297416b92a72a7642f4b4784e30dce14040c485c7019e01f4b8942d786a2171432590251cda160469842cf8396089c3bd83af29c6072c113877b059e163454742cf8ef6290c60e42378396089c3bd83af114e0d4452e8fa5204d089e0e581d12a3e2a0407f822719d6163469e422794e2579455541cb83a20b6c0e582cf18420b3caeb41cb844e0bdc0e882db03960b5c14582372bf50bde16d82f717c2060c1c042f98e624bcc99590aa85ef074416d81cb0b020b5e60a82d70b060be45f842d7982a0b5c176c58317e10b5e60a838f1f12216c2cd82cf070a02e4b4096090e0a1c24113951d178e2d2c601813f0d6a114c16b8545258a24c406680431725072e0e882db059e0e1414582f7039630542cd82fd071e3e243d882ed17e202e46c39681041a1c7c0f582272a9e0e3c3c088cb10c6157c7218961182e1d5c3a98e510bba0d2c1a486311dc10bf616d81cb182a0be42c1868485f33dcc5ee41cb85b6072c2c0858d03da3dcc5f041cb85b6072c2ac854d0b0235020e5c2db03a20b3c17c8cdd05ee157c145908f0b1a07b40e582378b0208da17cc1d12c12163434242f783a20b6c16785bf2c121a142c682ec85e715346a042ed8b06305216dc1d1059e0e1403890c7030a588c38287090e1642ec2af820d0af207cc0f881c303923c1417282db0d0a390c1a890230b1a39b216dc3510abe559464e902285af0fd49c584a117e2131405c8d872b6d0b3e1c2879d10ee2fdc44c961703920d442af8e431f0238a482941d1870a07448648c4918361564167855f05ae4bac91887052da2139c7a7908685af1bf416ad0c7030a16d43848578859f306c8648c4903a25784b1182c7195609ec63a86fd12150b1e2c08c1a854f16d48d741d1a1920e1415396810e12074455b8003ad86000a153caa50b1a2a220e8c5811549066e0cd93671b0e02e434f93650919066e05c838522f22e4c9b487ee83032fc41538a4b195e0e940cd87490d8a1a7417881812bba4c6c70c84ed0d9e07440f88083274e070c13291391e0a123438581a72d0106061d2819b0e92060429595150b7604fc04092c521e9060636282f1074a066c15b87490abe0b1c9b48f0905aa07cc0c082cf0bf610f4b0184d3187244e456781b7198e3c445ee42d5951a175c3bb8cd3071a3ce2167d369074a1d240f981c31f0e17ec75e88a0858f0e9434e96a70d9e07440e18337058d074636783a50d8a580c2698555034e25f4663864103a10b1e1d287490d3a1d843c581c30cc2116475a410f821e049a153c6c5054d0adeb0a8a4a856b05848c842a7995e05ba146cbf10d8a1dec3d1869d234e0a3408b8bdc851b1b143bd87a3205e2b9a141c38f072a2dba13ec50d03d909ae57c84eb163d099e33e8379071a0b7c133883d112a0f242ec95e684cf0de45ae42478df21bd41bb934a846720f41e3422f81e6) (ReplayFast.packedGroup 6 0x68c00acd5302d63d842ec80508023004482a80151ec203340b280151ec2004482a85d300a35014827403d81c2023c72340158022415400a85c920a500660d18e46802b019406380150276490200ac0c7088637d407e809701363c64032852f0a5a14340b0801120aa05040df81c11d0a410c04a80151d7205f42b6803d2086412480e80cf01224a0c9d990571f760c4c3048c72802b3a1404580fd0886412400c8005059a037406080150fa6109c3ee9057042254bc80e4019a09209a404892832766407482b8fbb06264a2200ac03b1d0a022c1228051018600643e980150f76055480e826d04d2097c82b82c9101a3eea063c01120aa172c827409780ca04fc00890550b964904827409580224154249849f143e4122032c01120aa172ca96904e8023039c0e18011203a019478c80950a523e7ca198eb902aa528c824805128b6413c06380971976391a063d01d0496095412c8251013e3eec7f390571f2a031c8234097812e46cc823409581ce3e140e182b480cb039c0e1944d056a3e12008c0e7038601947dd80950022410a04ac1c329864cca032c32b04be4e54410401181d23a140088f190116039c0e18095022a0584168811101821f4c032830f12a621f497a90531d72415c0ab8433190101960748e8500223c6404582d101ce070c04a80c10fa6201c08881151bd20c8c0b081011c8e068c75c810500ca415c49287d9266a529c82983352091025606e8cb11fcd019675c80f5042209b404a8065209e327c82980df28a504460738161049a51bc82b410185a234245c4828b0fa6201c6c08f95273e39942fc81f720ae09346a3401181d23a1408a80e702c2236404d944d032e066429c830f0656414c75c8e4720923eec0ab8505084a523c06c85270f7a1f040088d4681d30354073cf6101ce175c82940e7a21e51340d740d78516063204fd01d04a2027c7ca40d38f8e212c05840cf876e001201ec265007903362e89052811f036c742808f01d2413c06b80d30b9a12b482a409fa03a37a4125825504b23eec7f3809f20ad032607280d9209e3a14027c1c71f4100f67ca825f1f7607e4027826d20ae020401b8005007a065c0d18f191c8e050c04482ab0f8e1f0c3fe9505041e411c2f6910f1dda041c3d383cb07dd031e13180c9018e4e9480e40c9a86a098c6f481112611031e048905302ba10ac08081fd07b6098c75c96310ca2086c15685ed018e413c064846b1af103265db83e4818f391c0fe821b0bda19441458a3a816b055c01d842f18f902c61e6842107c102be2f085df084e02bc42786328053120c21e80f9005219ac9dd40af8bc617842138402813f4d5c018829e813b50e426085150581010e12e8042813706dc0584019893e006203ec08901ca19ba03cc38f04ea0ddc346406b83d2078c07780d280af1f9c9ec402b8056306c15b83830006015c60a8e6d224230845738b4b178e166caa086b50a1e08841148c1900d61c7c0129681105d01ae964837b2d7a390a02bc02b0706306c43b83a3149500ae001802b2bd6305a015c02b0d8a015c3d180c880af305457382e316961aac139805703021cac8908bc70c5a555a02bc67b0bbe1d7422792d52b8900ae60a86a70ef61b1401587a30b5618b446688652642469c5f8402b8cf6177c58f828d089e00ac2d28aa71a2a22dc5cd8a732a8242a2015c44f0d4e19ec2ef875d173609cc4469302804b1c943918c16802f0a1c0c5836e80131e7437e400796e616045b74003800e1b1400180ff002e578400487450d7e40bca9594e327a600948a991072d0e568a004c017070a000ca9195e101fe001c362869f205e54aca7183810f1e0024012d36521fa433c8a6856912bd007e5a0822a80134884362864106a23e9455e80091ea5000e01283852e1e1c2400b80070d8a00ac001801e805708ac81780070d8a1bf416a95da804b005c0128c1505aa292a00bc017000d009600386c5219215ac30b801f800e1b141c2869f0172361c0cd801f0b7a564c18684d907de42240d881b302ce464200fc0070d8a0e1434f87610172361cb40819b0e0a1b0cac9830d28860a9426e850129fe08bca2781c50361005e36290c8800f07440e580cf000e005c1c286d7003d005e35c86bb070a53e412d8017004a431c3a786bb0e121c2c7bc834127ce0eb40388f7a804b0e14b87820d129e1c146df4017870a3fa405a86bb002e08340b081f4802f0e147f480b5026e07d435c94f904b61af435d970f0e1649fc3a78339075a01c432585c519fd001e06781cb03a20e1434f8017000e00943a7813d026e00ac15a801f2e1e54aca8f86e7280a443c384870b00d602e405a80af2cc2015c13f82bf042607f41ac801b067210dc26f83ad00e222ca02bc02108be13a4040821b00ad01ae1c281b480af0af415f9363016a02bc13f82190036012c36e402b826e04f434f8d9b0dda0bac8a6811d005650cc29c8449221e0e1434f87612a5606d405c9579117500ae09b914d0ec21a7c37283852c96257caea80cd017200ac03883ad00ae172c3684057875a015c51788091ffa132454e4057a0c217647b3402b870a257c06680b900ad009600380170396074434f80250dda00ac0b0914c8057366c1c2820c804b001c0e581d1070a00940158bf7056a0832015d51f0b8d009600381cb03a20e1426f80252a3e)) (q (ReplayFast.packedGroup 6 0x3240868c1082030324080858d1801040661080c982020384086961101921e74273410181c216d400196230192157c3ce82f1157e09042ea85cb201103860ac8145021a000c0388a49045623944708a2b148a056c52a879d02225974525810124fa29342c68a5101c2291c30580050566294cb888b0a82b709d41bb875f0d521334171913b0d02225444e90b510261bfc42192a306be5564226845108aa0f2418082ff2b9e208a0acca5b021a29240388003028a16848bb88c9216a28ac52280792546291c0b988b8828b01c4519838d1489050e1c78c9c821b0434b3b8071148904360869677000628aa086d677000642cc230810d0b6215cc8de855f0af60e240b992a3219a20ec3ce837714aa0b8cacc82f103d60e9a086c2752cee01c400190b308c2050ca0c95d10afa16541d6810114b603842f28a33118e04320a1d67700e250640b990b32cee01c40018a2b0456296c0a1859f1499050e97988c9216a4a8c52241418f3e1d1cb21413d8b2204ee2c78bf0826f1dec36287a301ad04861cc9527216e21ca08dc74b147d00f601e800e823301bc010411383da322a088c5591495040e1d183830306557c1b6866d0e2245b2080c22b13da292a068cc4901a229aa07ec2f11452001207dca751692298207ad03b0ada3c5a079c38f0bfe2bb46958b1e811f023c5fc907081d3233c64a4007871e0e54003400d8ec21a74006404f87e6541c02740e785e2277c00240e585e2088a070ca2b05b228ca06fc0710055034653e827b1549033e36282f0819b1ca455340c98b6a061492640c787260d1c7bb40c394ca0d1c55840c1885e542205fc1071951029e3d291ac813f2abc781409d81ba475200cc021028a14d400c40778d8a01da04dc31b0b024d2204bc1830361007e00f8f4c812b1a4c21f84471d81024666f972519d9023e282884080fb02fc743407b823a59a2039c74d251e1462032c2f100e5017e1c383690021017631095310c3501561358afe80a31e5c2de9672809f4db4aff86f0802b02e400a404b8e461cca024c6c5055100f679581e48077009481440239efe3e0a00dc5fd043d006602583d8802b1a840118b232529004600d8011007a3d82008c01920a6004477680491d9a145482480151d0a071c986803a802b006482980111dda012428a90491d9a143400d805f00ba005475c814b01be03748278fe7057210dc2538f872a16411c01b8e890d8a181c28490572cc618d201dc01b1c8e03947d0904e803700647c2801920a620c400d803b009e412421b801920a6004477680151d72040c0a580fd09d211ac024850d0aa24a2c20a904707961f8a027c01920a6004477685150093012401dc01920a600542828eb88037006c742801920a6004477680151d72124c01d804f2092145414e404f8032414c25380948077006482980151d7200440288eec80370064829804f20aa173c82780f30ba23d840088ecd1dda005475c8103029600ec02683610fce1fac3ed8055221a006cb188122803710f400d40558032414c0088eed002a3ae4081814b0aae048a028c5510aae4d22027c019009e3e1200dc245013e05b400d404f809e00646a9404980223bb400a93491d71006600a8eb900223bb42af850d0639005600a806500223bb4083801900a20124823405180a2413c03d80111dda23b4829836128723b3415c9048809300540d18e47011200640088eed020e0144827807b00921f0c3f881790ada415402a8051209e00540d18e4708fa03f403d816700223bb40268151287210ac2819049086e129c00d80c9172d012623e8051209e01ec00a80111dda519ca5f805b01c63a14095812d1fce01248298ecd2872071c068904880930144827801500223bb422182150086012200cc051209e01ec00a801900ab54b482940198fce1fcc00c8e8500223bb40838051209e00540d18e47011205e42b6804f20a9006600a805501b2006202ac08b00223bb40a887eb0fce041c00a8051209e03f40b3804d00fa3f9c02a9057285e3e54131801b087a10dc8239049007e0f3404e8eeb0f56181c0ac8fba80fb004477681510faa0054028904f01fa059ca7d8fbb17f6415c219825719e20062028c07d1d0a037c0478f1900223bb402890550ada126c688405180fa3a1406f808f1e32022c048807b00223bb44769047012e01447239467263a1f2a04bc01500fa3a142b580972956006204bc015012201f4742807b092612642e085bf20920724053407d81220044776808f1e32041c262807b002a01f40e381a311da391c823848922b20224a4287c30fe205e42c08a8480fb0044776808f1e32041c00a90550ada068c03e8e46812313147c2407b802a065c03d9053012202562e49054812300447768f19020e01ec04890470a1a00540d18e470112414c0088eed06c21f9c3e280c928cd01ee04a8443209e01ec2e5905480f7024404a8443209e01ec00a81971e32059c0088eed0346391c498915917e2160474f948b1d090256a4f80148123238c00a80190022024482a90530a1a005477681970c7e3c62048c0511c8e414c28680151f0a01940088eed02a2041c04483610fce1fac3e287d501223e8474290ff0635024600a8167038e0724742904301b22e24a2b82cd1f763f9c07d825d24e6421421e904928aa413a047c197002901960cb8f1880a3) (q (ReplayFast.packedGroup 6 0x198431195ed04720a2200fc04b0d5a1974454400f8002006c005822b001a30dc3988c230e4a156434e80032bd649f46198be10f4609d41c7811b185e1ab48b3865d1eee23244548343216a46ec9c08623227219448ed8a4e801700346118a4f001a25ac4b38003001e16ec5a78c0726ee040c6188be100130e340ad40018002002c30b800880170004004800b2bd6007c11580230b021b1493e87a312fa000c012803b801e292a012c6c50f461d1400186bf271a188c1ba84f50b2e1d746018bdd15ce114c354827507da553437b804e8047008c2c08c188047154c27a859700061a9431488bd07fe008c57291510e4a300a011c6c524fa1e8c2a98003001e292c3929604803f002c0008009162e1cb4b2b82c68017000400484f50b2e14340058c410456154c00f8c3b0f3a00ec2af8e130045007e2a987350b2e1b1402a889710c6018400f80250ea5018635f87452522305a02ac00315da0b8c87d82011812003c528400b8d3a11ac00080090006015411587350aa61a6c3b985f1116222a41ed886510aa4c6421083cd0016100c4288803296d002e391800b22a213148ca8ae480ab08ac0008009162e1c8c2a985df09ea165c286800300461e74577850d0b2e13d42ef85530e46008c3ce800300aa003c52a40558d0e14342cb84f50bbe154c39180230f3a1d7460684530c16310c5a8804f8aa61cd443588b11e5a1462011c00d234e157c847858117ba306c8e3806d178d00262868003001a008c004869d185a2bac61b822b009e30c43ce86bb234e08240368c32809f0b8c39a85530d361dcc31685f11162301c1ed88650c9a4652004c04f00aa0034004853319b500263d1800d00110156006879d186d013e011850d00060034030804f185a2fd460a80550abe367a030c00d0006039a011c22b24fa0034004800d186d00260048c14800308ac000872d0d2e167caf58079119621a4431802325a65adc5ad4023801a30542cf80010a1a01cc0f695eb00f2234442188cb10c621a44668817119242d48ad877b0e5a47bc3d1968106ea2f7439d855309ea14742cf918f26321b143bd80030ec254741c790e1015e15c40ba810702561f9c011835f04e209d413c867112222b941fd87aa80470e3c27a85530e76167c37c87530eae01840648ae712ba0b8401140af8cb6081a03cc00d000e4bca039c58300e6003460a407388d6006e00695fa8003167c001822b0aa600048c4801a800308ac2cf855300061cec05b8079259201cc2c1800080e7167c2a980030e7601e4964800d17c230c45758c2d17960e3c13a82e90f02232c464886910c642d48ce804b06be188c617870100e501e637c872315da2f8c1c782750f0242dcb7a4001816e08ac0068581015e00044368078800313d42a9873b0b3e000c00693190a36147400387811f12233446588d10f6221e440b8863108646743ab862b00c20d2406485dd01d60002064d0b90f0102be0018ae706ee2f72000c4271462000409587eb221a0f7448885f512dd000600081070b4e4b3a030c34b0692109c3ad81ef142e0ee41e18781119603243f5812b00c204246ee80af23b9032688683dd00720a5c48840b78456154c2cf80df00764b242c0800d01672f2cb0a8a4e80f3001c7c44071820a482c091406dac2e0bd42e0405d8d6a2e341124055801a2cd41798c14801b0154006401b826e2bb2006c05d00da2fcc00d8071000600342c680e880bb1434006801b0ef6038408687a300ba01542738071030a2f6c926838f0abe33bc83381c91c090176001801b001a1dec3d1805d09921634038927d183603cc5ee405d80aa09f400d4055801a006c3bd87a301c21a7422d81850ddd008e37c8301233a1d5c0958bb90fd50036036810d001a33bc601805d00360e3c348877b021a3014115859f0e7654749798bc5119659fc4348863181645c402592cb18121cb442e400d81c201b42af805d00360e3c34887610b4245dc465884d00aa0c3c03c822b0b1a156417c8b1503da0d0c3118003030a116cb0796af21761bbc38484f10e361c3c27f84fd246e1944300806f004600840d380b7046a080c177800d100a2a3466b86cf03b60f6c1e18ed12596142a03cc05d003601b407080032a9e0e3c2d09177119242d4465886310d21acc721822b18262b9c13a80792dea091c5f88701233a5abc28c86230e1e0fd41ff8b1080ab017400d85a100da0d6c059800300aa0ddc0908bc68167006c39e805d071e16848bb88cb10d203843bd822b2a3a16342ac8b1517862f2439f911f0c465abc5e783f50e1e535a036d62301c10176038805d00361dec0709623022616345ee405d8036038408691a317be2f6c8a388cb10d2000c00d80e123462f7c2cf810d17b6329422d83192d5e1c24278870f09fe13f45ef851907ea1a4403683ff17ca1ae4240805d0c3258a2036c51907ea0ffc5f286b92dfe18dc08c401b8192038400180712c46061408095192d5e42ec2ca84f10e1e13f41ba8111028a32742af8c2b15ea2f5c610822b17da2d5c13a838d05b2006c0118c4101461a1ca69829b188e5a8440a401b81c2588c61581852d5e13f427f870f0e121a7422d86ef2a32000c086876107d218dc20a8c4707fe3fec82d958b0dc61b5c373919b03b6494489c96a700da02cc00d414581c20614080869d08b61bbc06487a28223) (ReplayFast.packedGroup 6 0x418c82f8437091500d672480392bba419c0b68005037a071c0e18f1d022a3a1c70a8ef31a12054416e85ad006a107c245406d81c20dd44418f692bba419c0b6800502a6068c0cc8ebb1e3a141499a87d90f9e172483481c703863a1c03680dd284a0c3ca3e85ac81c303b481340d180560e8c0cd40cd8e265a0a062c7f70faa03140eb8e830b424c4a062c7f50fd23ba42cf81e6818701e4040c583018d01fe66e85bf207501ce374843d2dd901b6779934f1d7501960c98020805b00b408b405383f22d1c1ca80ea806705cc0024011803a004200fc1450b1e2a4200ec01d0066180a00ec23d06fa03fc515823d01fe0df4019822b06ea45f4565801f06a20d1c1c88053074636cc110855f0039014e1158af51a720be45734033847a0dd402c4013868e004c9bf4031861e00c401e800a806303141878200804758440b2858100c9002e00580c50abe07dc011812102461674016811708d216d4b858118805b1604036402380ba002c06281f72d6e09ec4548855003211a42da820102b6134c2ce82188033160406340138e420de41c58653107a2cea005c00b2726198a005c00b0b82004c02992a503c9004e10280130b1e29da009ca4100260334536864f09e62a9a009ca4107aa004a005c02300161e6c00087050e221c3c0158a41003204dc08d80f3068e0e2c2a990651ec6409200cc0c309a61d8c00c85850b2229ec9d08072803303445368ac107160ffc82e841d2516106c84c802d006200cc03f80812282006411f866881a30f542c88a5f0b0a4e8453340c39532051453080c31525008e00585950f36000401580230b3a2a640a28a6101870f5453a402382ba299455880c314f21c849bf83790716194c2e88232801746b43ca87470056008c29d80d10016290407d82051e7608aa011c7990f2a1d1c01591ad0a76002c52080fb0abe0ffc83e950b1272421c8c584c9004502b61038c14805700ac05680e10e92087c2a9854d18cd03863a4801f022611a407085851795044e3a487450e5e1c1409b8a6d14d21a2c390837d15ee360c8a886230c4e23045358bcd102e1a3c300820b053228d2056c0ad0056087c3a487112bc24bb4b2f87910f12044c847859714cd044e3a487471f4502b63a3855e80d71614541402b80561c3c2c885850b1e2fc49528c14805701ac01e802b0f0e1e4410f87490e8a1d1c08981fd0aa60d440568fb12071044e3a48194815b409c8168391035501ae01587870f221d241a88195031a409a015c21f0e8e00ac3c483a300d6496c2a9811a80d7087c387859d0b2e0514b6e8112805700ac35d821f0e921d1c38892ed015a037c01e818304060dcc1a8819503fa199c143855300d640d46bb942b23860bbc31d402b82de05cc150802a82df0e8c8da817302dd087e3a380c90e8e087caf08a4c843f087c3a38c6f0e923d4457492b1169908861be8ae8843f1d1c3a48bc8843716445f942198e7e2f92039cbf10b1e01ca109c2e701cd06260ba8010812302441ca81d082df06240b74141820a482c9ac400180020502108c0010461029e00080a6841f000413b420d80020c42024c00100910826000822c840f00045544205800215d2101c0012ddd08060008c7083fb000462741f980022efa0fbc0011cd107d60008e6283db00041b44041800201020f2c0010cbd07460008a368123000404841cd80023a3a0e5c0012ac506ae0008b9083370004b2141958002455a0c6c0012ab5062e0008b188313000459f41878002488a0c0c001243d05f6000922482eb00043cf417380021e920b8c0010f41059e0008a0282cb000463c416180022d520aec0011565056e0008c9282b30004680414580022a6a09bc00114dd048e0008d0c824300046a6411b80022b1a08cc001196d045e0008d5c8227000455c41118002350a086c0011ab104260008c4a8207000469f410180022e72079c00114fd03ae0008cb881d3000468240e780023582070c00117a9037e0008a588193000461440c7800230d205bc00115e502ce0008c44815f00045c2407980022ffa039c001191101be0008c3e80db000469d4065800231a2030c0011a65017e0008d1680bb000460f4055800233da01ac0e31a89008601a828502c60dcc232846706160082027d3e9035500ee00092251aa100ae0008ac2804b0004115802b004a09ec2c78bd4804b0004012802b800208ac5e38c1f17ba2d645a540258b1e2faa011c9bb17e1007e57c80010b1e2bea00dc001207d003e1028b44801b000402f400b97ca2a8c534400980021e8403240039eda077a000c0010012000c57340098b020004001800d15d50006005800f1842002c0008c13001a002c0158bdd00121e7400d4009803e306c601895d12c200245a5401f800600ea00dc8991495003e00580011826002c0068c150b36003c1bb838f039a2074090827514962f1c115873125e6232485a96f505f6006c60c86ad16960b6416988b504420d0c8ed401b801604dc0068c150b36003c1bb8275071e160c0908bc70e9e306c0e6881d102e19640018a3f182e2d2c343805c801f00340158bdc8017160400d869d00020034005822b0ab21c9461b800f185a01bc00f8be1161e031c059401f8d0e00342ac869d06b6045c6198c31003e2c3c0068c2f0d720e3c1bb827506b61cc400187610cba446c454844b2376)))) (q (q (ReplayFast.packedGroup 6 0x4e00881751d0d0046008805d0022004c00c401180263762005c4890015001e00380de801f03341a88f550bae40e2005d1590005002606f80090016003c00c40098022002c007858d0006005c004401b8b1a000a008c0112c22012400d400b801e0172003c00b000d003e6ec800f002e04f2007c00f001a004cb79400f803e5bcc0074017a54e02e422d8765030a5abc14887090e1e00d403b8100801f039400740118026180a005c395001d000e09d80788003037c000800303da45f40c18351019a2e3c0ba81151d060164008860303da01640358183171e003c7db82cb000a54447c9958b019e002c813917d081e11ac90d806901e6019c03f903d01c2062c14a8e45002e2f2c114810c802f03d42c081c903b65ae47aa926f0052036c0a34011a20a49140028f931cc20a3c07e80a90c89002e04882d1059a486c7db96270009000600181ed001633cc0008d3701321c62000c00b01aa33cc001817503da45f40e381c506a20334ac280f516c20002005c00302ea07b406f917d06a203347aa80972d724fa42e684ad2075000e001810903d9000e06f81ed25f2000c1d181f1002e00440f6801f03e600f41d180af017600740058022800707b406f917d074603440c181af0006025a012c1750055006e0168dd9014e07dc00d80250b02133402f85a300c100962c0805480371afc012801b01bd009600f8024805b3764053802d003e305408880ad01d25374086803101bd006e00d9618814f029c06f402d81be00b4173802d01ae01242c48cf481af160433e801f193620945cd40a78b76006c1504031874a029a009c0130b6a037a009c0df0396009423480de800716ec92a80028003004c06b80010061035e00980df00620a9c2af90651bb207da018c17520d1004e08580130a1a00040ba8f1d1de615b40188045820e05d4aee9027029e4cec09680890fce39243ed81a32a5e3aea018c1750b92419a008c0110365000606f80012371004e06f80d7054e004c2cb803105ce080a018c0df008a180a009c0df01ae0a9c08581e901de00c406885850b2232845f98045002602bc9f480dc8027425c6358013045500c6088859902b21b0c01881fe81af042c06b95192ba204665f7817d0b3e086a06bc1eb0232347c66e8213174204442918591164a2fcc85780d704ce17da08cc11902363b2208cc513023a04640ba9066823b145c78d811b8ada167c109411988722caa089c5d71d25043e7e6906905a23a5207fc10f022603fc03c4113821e0874040410f8b22087407f8bf101fe16245fa410b83c6037a084c18301bd040608781ac81bf292c2c780de819b39b42c78194803f1b1400f40358d8a00d2004c6c5001101b6066806c80e701cc03640e58d8a039204ac09500d901ee03d806c814f1b1405340fd848601b207dcf7500d903de0fd806c808f011c03640f392ae01b2078c2af00d903b68bf806c81d7102c03640e385ea01b2070d58d00d903763628c7a81af5824036406780ce01b2062c4e100d9030e31e806c81831b7c03640b78db201b205ac6bd00d902be35d806c81531a4c036409d8d1e01b2028c4e500d9010626f806c806f136c036403389c601b2015c6e900d90086378806c80235684b428126801f003c2348040801f2d5c008839f02ea060c0b0835b001e0d4478b85850b1e05ec5cd87f70faa00741c491e92d960f140f581ef018a35f491481dd1d0500460c18011005600845d6402b8b0a0582008c16116ae46d40ba826f02c21c84398801d0d161bcc0b080110b0a16440328b8b05ea2dfa008c01f00220dfc036817101ae2b2a008c01f02e2004400480ff025e074200fc02b006600dc00f809d05e100ce01b801f00a200ac04e8a29006502760c7837f2e1a56143c78011020216340574051806e007c23481d0806f00ac234845b006e0164b19837f0f1e03f2015c041003f05cc05495e1003e02a4036809d0abe00acb1086c3225a19dc02882df000a43f47c89365219e3812054c2f1157e001204ec8ad248e007e03686ab01be08ac00f8721099a0b7c00e9144812b110c04a407d82d249fa022c045041901b660d858f021100de0c78162806b1a847b88f4b091d005601a819700da0054104803723f900d637580351ed20efc5ca9026806f07b41458035033206f40dc81f11c9241a474385cb0b9203c483190670926110c08e9366802b01b410481ed003a031c00a80b90b06084200ac06d1d76392400a83750369005603e9027041207b401a801d006e05b48a680c302fe005203ec209003a031c0f6828b077e05547b4807d08d6160409287df0f9202a46798e8680fb082400e80c280db00741ba836b00da409c1df8f69033201f49bd819480fb00d400e95112a9202da036c375006a0dac00e826900da085c05b954901ee472a036c34306ea4decaa24035806a00140368e4901c600e4070837511063da4aee906702da436470480ef20c60454743809d0f8e1f0c3e687c50f9e215c06e80eb092601f407680b501823aec779810b299503b66f6824f04ae09247cb906b1f8250d430a8939064214c2075c42f000a038c99e82df08f2135a06ed06301c2577483385cf20d100d6002806d1c920a4c070837511063da4aee906702da07cc01a906901ba06fc0dc8ef31e3a144c0a8893d23a6333a06ece8701e2342424d849f0b5a) (ReplayFast.packedGroup 6 0x4a40f5800b01be05d40f0800f0312005400bc00b2c56037a00ac1a9103d003e00881eb001605d4007860516ce3232007c37503d6002c027801103d605d40048c8d012a4fca005c011003216fc0078f8b0a96143400b8129001605d400a92d90b2a37640f7805d00221604109816701d2045c3988cb50e4a232c964886302621d5c3a987eb25960d2409c8ebe801f004400c85bf0a1a00540058017003a037c0ba8e0523ae4d2444f808f0fce184400787c5035a22dc0e9800d1db2044c145832d0bae394a00cc011002a002c00b801d01be05d40c285af035a157c7028611011e175c761934f061e003a00ac0110016005c00e80df02ea00247528015030a16bc094855f1c0a3e0455a81f524ea00cc8df40158022005c2df850d2692163c00c400b802e007406f800b002205d40098e31002a067c00f8f0d1eaa041c04480cd061e369c3f387c50fe605dc0bc835b0b06003414580aa802b00440ba81890362025c0c281d5041e001c7b44013802206740d4800183120084000801102ea003405c86028017004400a801302d6002c0d48189003a05d42b484430045000607f800080470efcb5c4021804e082200ac013019600440b58175280a00245ca80208027004400581a90312004c00b801d02ea3814049861101f21434715816900fa023400a80db27d2044a00ac14d009a175c79290711f3a4244083803f04a610b495e400b802205d406f801d003e0054005811303ba008a00fc0091abe0d44386801f01da1c0a011c5d71d61007e0048d5f00fa1c3407d800c801700440ba88e302d6501400540158022004c00b8129003a037c0ba80bd03be00541ad839f06a203340078f171c8a007c083802d0a1a015a00ac0110026037c00e8017025202f40ef8175002a143400f80230bae3c92011c0110321007e3df88e3001500560088175002e004c00f80df003a04a405e801503bd007e0a68e270bae079c18d85811ca61f9c2c18eb711c6200c72680b11c95005600880db029a05d4006828b065a1f1c1d487e9061e04c2009c011002e007406f8175030606140ea81d3033e06742df81891db214341da80131c92021c008814d001a083c1458d09014a1f1c3f48131073a005200bc011003a037c0ba8017003e073c76b80231d31007e008801702ea007c74c801d1dae008e2ec85d71dfa018c780401f8022007406f817503b2076c01c801f004606b40af803d0b7e00c42eb8eaa806306b40048d5f0e1a03c47e94023802205d406f801d03b2076c01c8f811ed200f42df80650045007e008817501be00740ec81db007200c475281a9003d00c6008817501be00740ec81db0072007c0d491d6803f00440ba803d0125005e008801d01be05d400b8031003e07640ed8e6b0072044a00fc01102ea037c00b8031003a3b5c00f801102ea037c00b811f003a06b4018c1cf03a6397200bc011003a037c0ba801703aa073c76b8ef3077600140088175003a3b5c2ec85d71dfa3c0410a83b91dd1005e00880bd023e007406f81750062077c01a8039002e16fc01ec13f001d005e00880df2c4601940ba8e050c22023c004803d000a07349a8801705060b345cf403d8562003201cd4a503bd00d608f801d035900c6008811f003a037c0ba81db1dae06b400fc0111d96041408f92d90bb2175c77e8f010c2203e487b84431dea11aca1d8ef91f1614948df401d8022037c0e181bd038e07240f88175001200742df850d003e00d401880391de6010c75d40319cba396455a80311d2500e6008800902ea07c40de81c30a1a00d404580391d3200f478095dd246601140c481a7005d01161ae8140807b0044082808b02ea055c99a85050fb21f7c03887f10f920d740bc90ff0312069c7114039802200240ba81f1037a070c28680350116041c01c8189034e00f4022912b06c21f9c3e28ab521fe3882022cec30087052c04d403d83e200be0178602806b3b2c74d8ab51e4a00c62b480950c05007e008801d0b7e14340ba80df038e070c0de81c903e607c40d281a30312007c0188035007a3c94aee83b11e2d00f600881a50312068c0ba808b06ba00e47808e2311c600b406c8fa900161f44a2b80050886010c76e40398116216408387f50fee1fa43ea8ccf0266016c1c89424806b397c72e8e931c2a2164aee87f51d061fa405f4031802206242868175022a00c472f8e5d1c2a00aa018c011031214340ba80090062389c76585d50072021c06c8fa902a23c8400280b7018205247948433006a1f14a5f946708d601cc78f40358fce1edc098824504b20c3c1ab8f1680631434004808b06ba00ac71185d501b23ea477e8005018200b43e894571dba589c941825d01d60212016c7c50fe643fc0bd402b90b205443fa87e9199d007e00881a30a1a05d40098f1d1de639240458107003e419c1f3912a803f00440d181751c921434022852511c6160c2c090ff20be034c82c401d8022037c0e181bd038e07240ba856b2c460074187801f00263c7477987cb020e1fd43f4812b02a200a62af9066803f037c187801e804700440a18318803f0044032856b02ea0034104828b0312014c03a81a70046397400f8e58804700a474d8e211d32041c0114029803e3b2c711810500470364996401f8b1e4d3a00ec01101be07240328175019a0d441729026802f419c6f1803303e9)) (q (ReplayFast.packedGroup 4 0x6d47818ec526923b9c0508046800b0044005800f02ea000406f908f191a07dc2868005038206ec0e28f031e4e3a540a88ccf23a652fa002c01101be07c40078001001605d4834800501aa53847818f27156a0224762802b034a062200ac605211607c42ea802f211d00168348e950d960b3408792830009004e1a88014801f0044009800f19f2084a007c00f2c46037a009c0df001e004cb1181808027588c6ec400f8022002c06f8cdd2c1e0462000c011001605d4007850d000239542ce859f1a1e154c2af8e5280030044000800f0022143400581750abe3232007c01102ea003c00c801d1c6200440058175191a181407c90f70172037c009800d0306005a00ec0110016037c0ba81f1003e007472a401f802200060cc8000803b17242e5801d1ca5006600880df003206dc0058175003e3954000c1a70001007e00880df003206dc005801f2c1e591c00185910075007e00880df036e0704005817519ba04fc486835101ea2d8481340198022002c0ba860504c23232007c00f00310076a028e4e803300440f5800b01be05d43028c8d0886173478191c3027e2df400ac0cd2075003e008800b02ea003c00a819d103d005600881750016003c00a80df030600440f5800b02ea181464681b508864d4405c800c802b068440f400f8022) (q (ReplayFast.packedGroup 3 0x4e00b8015000a004c00cc59b018d001e00380c8802f000400380150b7204442c0805e800f00540028007001200542868001002e000c22b8037016a00142cf873b0f02232c43480c709ea14641fa806d0051005e00a80808017002c00ac0012cee037a005c007000b001400540118012027405a804101860042002c01b01be00141488000800b1604002401180220092007c01102e9002e0088102800b00440734001802205d406f800b0002003c00280030c0611f423c8e5720e60f4c84540058022037c005960f08d605d40078e1b0002028c0048dd9002a014401980050abe4b14017926b0a1a020c09a816b24ba) (ReplayFast.packedGroup 2 0x1e002400080050b22038c0014005800a000400380df0b7207da003c0050002152c00a85c900122e8c01b8602800b037c00a80050016000400b800700260c3c45b813f0c5e003400c8009018a00140c380b5211e1e0c4658863016608ac04f804b02d601bc00880f700f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32262 : (runProg 6 (evenMask 217) (s32262,get4 s32262 0) p32262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h32 h46 h48 h64 h78 h87 h90 h96 h106 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32262 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7673,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4640 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5362 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2608,Z6646,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R Z7832 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z4978 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z5504,Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6983,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,(R (R Z4110 u15 15) u124 124),Z387,Z387⟩,⟨(R u57 Z1254 57),Z5106,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),Z5723,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),(R Z7286 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4306 u26 26) u90 90),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1535,(R Z5254 u87 87),Z1535,Z1535⟩,⟨(R u48 (R u46 Z2349 46) 48),Z6074,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨(R Z3234 u64 64),(R Z7482 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3550,Z7699,(R u65 Z24 65)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨(R u4 Z1822 4),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z6747 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z225,Z3835,Z225,Z225⟩,⟨Z1104,(R (R Z5013 u15 15) u106 106),Z1104,Z1104⟩,⟨Z1998,Z5551,Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z7079,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4180 u124 124),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1369,(R Z5155 u106 106),Z1369,Z1369⟩,⟨Z2217,(R (R Z5765 u106 106) u124 124),Z2217,Z2217⟩,⟨(R u57 Z2947 57),(R Z7387 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4384 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1592,(R Z5277 u87 87),Z1592,Z1592⟩,⟨(R u48 Z2409 48),Z6238,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7567,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,Z7736,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z4935 u15 15) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1860 68),(R (R Z5407 u26 26) u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u124 124),(R Z6828 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3877,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1125,(R (R Z5048 u15 15) u124 124),Z1125,Z1125⟩,⟨Z2028,(R Z5663 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2844 117),(R Z7162 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z540,(R Z4236 u87 87),Z540,Z540⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2237,(R Z5793 u124 124),Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z7429,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z737,(R Z4504 u124 124),Z737,Z737⟩,⟨(R u32 Z1620 32),(R (R Z5313 u26 26) u90 90),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2449 u112 112),Z6362,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3359,(R Z7604 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3691,Z7784,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z4955 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),Z5456,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),Z6934,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4057 u15 15) u26 26) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),(R (R Z5074 u26 26) u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2066,Z5693,Z2066,Z2066⟩,⟨Z2902,Z7232,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,(R Z5214 u87 87),Z1470,Z1470⟩,⟨(R (R Z2290 u106 106) u112 112),Z5837,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7452 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z753,(R Z4572 u106 106),Z753,Z753⟩,⟨Z1734,(R (R Z5332 u26 26) u90 90),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6542,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7647,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,Z7679,(R u1 Z11 1)⟩,⟨Z859,Z4676,Z859,Z859⟩,⟨Z1796,(R (R Z5367 u26 26) u90 90),Z1796,Z1796⟩,⟨Z2623,Z6662,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3799,Z7840,(R u1 Z180 1)⟩,⟨(R Z1070 u87 87),(R Z4998 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1972 u110 110),Z5530,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2761 53),(R Z7015 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4118 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),Z5113,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2154 46),Z5741,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2933 121),Z7301,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4316,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,(R Z5259 u87 87),Z1553,Z1553⟩,⟨(R u46 Z2354 46),(R Z6100 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3244,(R Z7500 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,Z7707,(R u65 Z28 65)⟩,⟨Z935,(R (R Z4904 u15 15) u87 87),Z935,Z935⟩,⟨(R u4 Z1831 4),(R (R Z5388 u26 26) u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨Z251,Z3858,Z251,Z251⟩,⟨Z1110,(R (R Z5019 u15 15) u106 106),Z1110,Z1110⟩,⟨Z2010,Z5558,Z2010,Z2010⟩,⟨(R u53 Z2809 53),Z7112,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R (R (R Z4190 u26 26) u87 87) u90 90),Z493,Z493⟩,⟨Z1374,(R Z5162 u124 124),Z1374,Z1374⟩,⟨Z2222,(R Z5775 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R Z7397 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4408,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5287 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2418,Z6286,Z2418,Z2418⟩,⟨Z3318,Z7576,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7753 u64 64),Z88⟩,⟨(R u4 Z976 4),(R (R (R Z4941 u15 15) u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,(R (R (R Z5412 u26 26) u90 90) u124 124),Z1865,Z1865⟩,⟨(R Z2717 u124 124),(R Z6855 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z307 u15 15),Z3882,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1134,(R (R Z5055 u15 15) u124 124),Z1134,Z1134⟩,⟨(R u48 Z2032 48),(R Z5668 u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2880 u64 64),Z7179,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4244 u87 87) u124 124),Z546,Z546⟩,⟨(R u32 Z1412 32),(R (R (R Z5196 u26 26) u87 87) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2241,(R Z5811 u124 124),Z2241,Z2241⟩,⟨(R u121 Z3038 121),Z7434,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z741,Z4520,Z741,Z741⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5318 u26 26) u90 90),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u48 (R u46 Z2455 46) 48),Z6418,(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,⟨Z3376,Z7624,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,(R Z7795 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z4961 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1919,(R Z5471 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2742 117),Z6944,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4064 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1205,(R (R Z5079 u26 26) u90 90),Z1205,Z1205⟩,⟨(R Z2078 u112 112),(R Z5705 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2906,(R Z7247 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4282 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1484,(R Z5220 u87 87),Z1484,Z1484⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5866 u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3158,(R Z7460 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z757,(R Z4588 u106 106),Z757,Z757⟩,⟨Z1750,(R (R (R Z5337 u26 26) u90 90) u124 124),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,Z7654,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R Z7686 u64 64),(R u1 Z15 1)⟩,⟨(R Z888 u26 26),Z4692,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1805,(R (R Z5372 u26 26) u90 90),Z1805,Z1805⟩,⟨Z2646,Z6682,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7848 u64 64),(R u65 Z206 65)⟩,⟨Z1088,(R (R Z5002 u15 15) u106 106),Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z5538,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2781 117),Z7028,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4125 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,Z5137,Z1344,Z1344⟩,⟨Z2194,(R Z5753 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2938 121),Z7341,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z637,Z4340,Z637,Z637⟩,⟨(R u32 Z1558 32),(R Z5266 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u48 (R u46 Z2362 46) 48),Z6138,(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨Z3256,Z7514,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7720,(R u65 Z32 65)⟩,⟨Z942,(R Z4919 u15 15),Z942,Z942⟩,⟨(R u4 Z1837 4),(R (R Z5393 u26 26) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R Z6792 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z263 78),Z3862,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1116,(R (R Z5026 u15 15) u124 124),Z1116,Z1116⟩,⟨Z2014,Z5579,Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z7123,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4206 u87 87),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1381,Z5168,Z1381,Z1381⟩,⟨Z2226,(R (R Z5780 u106 106) u124 124),Z2226,Z2226⟩,⟨(R u57 Z3000 57),Z7418,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4472,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1607 32),(R Z5291 u87 87),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2441,Z6310,Z2441,Z2441⟩,⟨Z3337,Z7582,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,Z7760,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4946 u15 15) u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1883 53),(R (R (R Z5416 u26 26) u90 90) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2723 53),Z6875,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z329,Z3886,Z329,Z329⟩,⟨Z1146,(R (R Z5063 u87 87) u106 106),Z1146,Z1146⟩,⟨(R u48 Z2045 48),Z5672,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2885 u64 64),Z7197,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4256 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z5204 u26 26) u87 87) u90 90),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2247 48),Z5816,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3072,Z7441,Z3072,Z3072⟩⟩,⟨⟨Z745,Z4540,Z745,Z745⟩,⟨(R u65 Z1692 65),(R (R Z5323 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2461 48),Z6486,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,Z7634,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R Z7811 u64 64),(R u68 Z165 68)⟩,⟨Z1023,(R Z4965 u15 15),Z1023,Z1023⟩,⟨(R u46 Z1933 46),Z5479,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2748 117),(R Z6970 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4080 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R (R Z5085 u26 26) u90 90) u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2083,(R Z5709 u106 106),Z2083,Z2083⟩,⟨Z2910,Z7262,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4290 u26 26) u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z5226 u87 87),Z1498,Z1498⟩,⟨Z2321,Z6006,Z2321,Z2321⟩,⟨(R Z3205 u110 110),Z7468,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z785 78),Z4606,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1763 u106 106),(R (R (R Z5353 u26 26) u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2581,Z6606,Z2581,Z2581⟩,⟨Z3441,(R Z7659 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7694,(R u65 Z20 65)⟩,⟨Z913,(R Z4700 u124 124),Z913,Z913⟩,⟨Z1815,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1815,Z1815⟩,⟨Z2660,(R Z6706 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R (R Z5009 u15 15) u124 124),Z1098,Z1098⟩,⟨Z1984,(R Z5547 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2785 117),(R Z7052 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4152 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5149 u106 106),Z1358,Z1358⟩,⟨Z2210,(R Z5760 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2943 121),(R Z7361 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4360 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1566,(R (R Z5273 u87 87) u106 106),Z1566,Z1566⟩,⟨(R u48 Z2403 48),Z6202,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3261,(R Z7551 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R Z7726 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R (R Z4925 u15 15) u87 87),Z958,Z958⟩,⟨(R u68 Z1853 68),(R (R Z5403 u26 26) u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z6823,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z274 78),Z3873,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1121,(R Z5034 u15 15),Z1121,Z1121⟩,⟨Z2024,Z5586,Z2024,Z2024⟩,⟨(R u117 Z2833 117),(R Z7136 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z531,(R Z4219 u87 87),Z531,Z531⟩,⟨Z1389,Z5183,Z1389,Z1389⟩,⟨Z2233,(R Z5784 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z7425,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z733,Z4484,Z733,Z733⟩,⟨(R u32 Z1612 32),(R Z5309 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2445,Z6330,Z2445,Z2445⟩,⟨Z3352,Z7588,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R Z7775 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4950 u15 15) u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z5444 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R Z6900 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3954,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1184 32),(R (R Z5070 u87 87) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2057,Z5683,Z2057,Z2057⟩,⟨Z2895,Z7217,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4270 u26 26) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z5208 u87 87),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2254 48),Z5830,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7447,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z749,(R Z4554 u106 106),Z749,Z749⟩,⟨Z1706,(R (R Z5328 u26 26) u90 90),Z1706,Z1706⟩,⟨(R u48 (R u46 Z2469 46) 48),Z6513,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3412,Z7640,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R Z7822 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R Z4970 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1939 46),Z5486,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2753,Z6977,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),(R Z4092 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1234 u96 96),(R Z5092 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),(R Z5716 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z7277 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4300 u26 26) u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1504 32),(R Z5233 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2344 u110 110),Z6038,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3209 u110 110),Z7477,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R (R Z5358 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2601,(R Z6626 u64 64),Z2601,Z2601⟩,⟨Z3488,Z7667,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,Z7675,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4641,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1788,Z1788⟩,⟨Z2609,(R Z6649 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z174 68),Z3792,Z7834,(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z4991 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z5522 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z6991 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4112 u15 15) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5107,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2147 46),Z5724,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2929 57),(R Z7291 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4308 u26 26) u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1536 78),(R (R Z5255 u87 87) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u46 Z2350 46) 48),Z6078,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨(R Z3235 u64 64),Z7486,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,Z7700,(R u65 Z25 65)⟩,⟨Z922,(R Z4724 u124 124),Z922,Z922⟩,⟨(R u4 Z1825 4),(R (R Z5382 u26 26) u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z6763 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3837,Z228,Z228⟩,⟨Z1105,(R (R Z5016 u15 15) u106 106),Z1105,Z1105⟩,⟨Z2005,Z5555,Z2005,Z2005⟩,⟨Z2806,Z7080,Z2806,Z2806⟩⟩,⟨⟨(R Z462 u14 14),Z4184,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1370,(R Z5156 u106 106),Z1370,Z1370⟩,⟨Z2219,(R Z5766 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2948 57),Z7389,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4388,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1595,(R Z5280 u87 87),Z1595,Z1595⟩,⟨Z2412,Z6262,Z2412,Z2412⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7568,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,(R Z7740 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),(R (R (R Z4937 u15 15) u26 26) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1862 68),(R (R Z5408 u26 26) u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u124 124),Z6831,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3879,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1126,(R Z5052 u15 15),Z1126,Z1126⟩,⟨Z2029,(R Z5664 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2846 117),(R Z7166 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z541,(R Z4238 u87 87),Z541,Z541⟩,⟨Z1394,(R Z5190 u124 124),Z1394,Z1394⟩,⟨Z2238,Z5794,Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7431,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z738,Z4508,Z738,Z738⟩,⟨(R u32 Z1623 32),(R (R Z5315 u26 26) u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2450 u112 112),Z6370,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3372,(R Z7617 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R Z7786 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R (R Z4956 u15 15) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R Z5465 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),Z6940,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4058 u15 15) u26 26) u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),(R (R Z5076 u26 26) u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2068,(R Z5695 u124 124),Z2068,Z2068⟩,⟨Z2903,(R Z7237 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4276 u26 26) u90 90) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,(R Z5217 u87 87),Z1471,Z1471⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z5856,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7455,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z754,(R Z4576 u106 106),Z754,Z754⟩,⟨Z1735,(R (R Z5334 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6550,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,Z7649,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7680,(R u1 Z12 1)⟩,⟨Z864,(R Z4682 u124 124),Z864,Z864⟩,⟨Z1799,(R (R Z5368 u26 26) u90 90),Z1799,Z1799⟩,⟨Z2634,Z6666,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3801,(R Z7841 u64 64),(R u1 Z186 1)⟩,⟨Z1076,(R (R Z4999 u15 15) u124 124),Z1076,Z1076⟩,⟨Z1973,Z5531,Z1973,Z1973⟩,⟨(R u53 Z2762 53),(R Z7021 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4120 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5130,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2160,Z5745,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7305,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4328,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1554 32),(R Z5260 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2356 46),Z6106,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3245,Z7501,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R Z7711 u64 64),(R u65 Z29 65)⟩,⟨Z938,(R (R (R Z4905 u15 15) u26 26) u90 90),Z938,Z938⟩,⟨(R u4 Z1833 4),(R (R Z5389 u26 26) u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,Z6787,Z2674,Z2674⟩⟩,⟨⟨(R Z253 u14 14),Z3859,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1113,(R (R Z5020 u15 15) u106 106),Z1113,Z1113⟩,⟨Z2011,Z5562,Z2011,Z2011⟩,⟨(R u53 Z2810 53),Z7115,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4192 u26 26) u87 87) u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,Z5163,Z1375,Z1375⟩,⟨Z2223,(R (R Z5776 u106 106) u124 124),Z2223,Z2223⟩,⟨(R u57 Z2954 57),(R Z7410 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4412 u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1602 u96 96),(R Z5288 u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2438,Z6294,Z2438,Z2438⟩,⟨Z3319,(R Z7577 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z7754,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4942 u15 15) u26 26) u90 90) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R (R Z5413 u26 26) u90 90),Z1871,Z1871⟩,⟨(R Z2718 u124 124),(R Z6862 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z316,Z3883,Z316,Z316⟩,⟨Z1135,(R (R (R Z5057 u26 26) u87 87) u90 90),Z1135,Z1135⟩,⟨Z2033,(R (R Z5669 u106 106) u124 124),Z2033,Z2033⟩,⟨(R Z2881 u64 64),(R Z7187 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4248 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1413 32),(R (R (R (R Z5198 u26 26) u87 87) u90 90) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7435,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,Z4524,Z742,Z742⟩,⟨Z1659,(R (R Z5319 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u48 (R u46 Z2456 46) 48),Z6430,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3378,(R Z7626 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,(R Z7796 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4962 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5473,Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R Z6945 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4068 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,(R (R Z5080 u26 26) u90 90),Z1221,Z1221⟩,⟨(R Z2080 u112 112),(R Z5706 u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2907,Z7248,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4283 u26 26) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z5221 u87 87),Z1495,Z1495⟩,⟨Z2295,(R Z5867 u124 124),Z2295,Z2295⟩,⟨(R Z3180 u64 64),Z7462,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R Z1760 u106 106),(R (R Z5338 u26 26) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6570,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,Z7655,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,(R Z7687 u64 64),(R u1 Z16 1)⟩,⟨Z891,Z4694,Z891,Z891⟩,⟨Z1808,(R (R (R Z5373 u26 26) u90 90) u106 106),Z1808,Z1808⟩,⟨Z2647,(R Z6685 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R Z7852 u64 64),(R u65 Z207 65)⟩,⟨Z1090,(R Z5003 u15 15),Z1090,Z1090⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R u117 Z2782 117),(R Z7030 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4126 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5142,Z1346,Z1346⟩,⟨Z2196,(R Z5757 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R Z7342 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z641,Z4348,Z641,Z641⟩,⟨(R u32 Z1560 32),(R (R Z5268 u87 87) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2365 46),Z6150,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3258,(R Z7521 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R Z7722 u64 64),(R u65 Z33 65)⟩,⟨Z943,(R (R (R (R Z4921 u15 15) u26 26) u87 87) u90 90),Z943,Z943⟩,⟨(R u4 Z1838 4),(R (R (R Z5394 u26 26) u90 90) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2689,(R Z6805 u64 64),Z2689,Z2689⟩⟩,⟨⟨Z264,Z3864,Z264,Z264⟩,⟨Z1117,(R Z5027 u15 15),Z1117,Z1117⟩,⟨Z2016,Z5582,Z2016,Z2016⟩,⟨(R u53 Z2820 53),(R Z7127 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4208 u87 87),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1384,(R Z5169 u124 124),Z1384,Z1384⟩,⟨Z2228,(R Z5781 u106 106),Z2228,Z2228⟩,⟨(R u57 Z3001 57),(R Z7422 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4476 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1608 32),(R Z5305 u87 87),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2442,Z6318,Z2442,Z2442⟩,⟨Z3339,Z7585,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3645,(R Z7762 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4947 u15 15) u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z5417 u26 26) u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z6877 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z3911 u26 26) u90 90),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1151,(R Z5064 u87 87),Z1151,Z1151⟩,⟨(R u48 Z2047 48),(R Z5677 u124 124),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,Z7199,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4258 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R (R Z5205 u26 26) u87 87) u90 90) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2248 48),Z5823,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3073 u64 64),Z7442,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z746,(R Z4544 u124 124),Z746,Z746⟩,⟨(R u65 Z1694 65),(R (R (R Z5324 u26 26) u90 90) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2463 48),(R Z6490 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3385,Z7635,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3762,(R Z7816 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z4967 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1935 46),Z5483,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2750 117),Z6972,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4084 u15 15) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1231 u87 87),(R (R Z5086 u26 26) u90 90),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2086 57),(R Z5713 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,(R Z7264 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z599,(R (R Z4293 u26 26) u90 90),Z599,Z599⟩,⟨Z1499,(R Z5227 u87 87),Z1499,Z1499⟩,⟨Z2334,Z6010,Z2334,Z2334⟩,⟨Z3206,(R Z7473 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z786 78),Z4608,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1764 u106 106),(R (R Z5354 u26 26) u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2582,Z6610,Z2582,Z2582⟩,⟨Z3443,Z7661,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7695,(R u65 Z21 65)⟩,⟨(R Z914 u90 90),Z4704,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1816,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1816,Z1816⟩,⟨Z2661,(R Z6708 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,(R Z5010 u15 15),Z1100,Z1100⟩,⟨Z1986,(R (R Z5548 u106 106) u124 124),Z1986,Z1986⟩,⟨(R u117 Z2786 117),(R Z7067 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4160,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5152 u106 106),Z1363,Z1363⟩,⟨Z2212,(R Z5762 u106 106),Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z7363,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4364,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1568,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1568,Z1568⟩,⟨(R u48 Z2404 48),Z6206,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3263,(R Z7556 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R Z7731 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z4926 u15 15) u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1854 68),(R (R Z5404 u26 26) u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,Z6824,Z2699,Z2699⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨Z1122,(R Z5035 u15 15),Z1122,Z1122⟩,⟨Z2025,Z5657,Z2025,Z2025⟩,⟨(R u117 Z2834 117),(R Z7144 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z532,(R Z4220 u87 87),Z532,Z532⟩,⟨Z1390,(R Z5184 u124 124),Z1390,Z1390⟩,⟨Z2234,(R (R Z5786 u106 106) u124 124),Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7426,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z734,Z4492,Z734,Z734⟩,⟨(R u32 Z1614 32),(R (R Z5310 u87 87) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2446,Z6338,Z2446,Z2446⟩,⟨Z3353,(R Z7596 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,Z7777,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4951 u15 15) u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),Z5446,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6914,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3963 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1186,(R Z5071 u87 87),Z1186,Z1186⟩,⟨Z2059,(R Z5684 u124 124),Z2059,Z2059⟩,⟨Z2897,Z7221,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4272 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R Z5210 u87 87),Z1447,Z1447⟩,⟨(R u48 Z2259 48),Z5831,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7448,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z750,(R Z4556 u106 106),Z750,Z750⟩,⟨Z1712,(R (R Z5329 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u48 Z2472 48),Z6526,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3413,Z7641,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,Z7824,(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),(R Z4971 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1940,Z5487,Z1940,Z1940⟩,⟨(R u53 Z2754 53),Z6979,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4100 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,Z5100,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5717,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z7280,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4302 u26 26) u90 90) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1509,(R Z5234 u87 87),Z1509,Z1509⟩,⟨(R Z2345 u110 110),Z6062,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3211,(R Z7478 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),Z4632,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,(R (R Z5359 u26 26) u90 90),Z1776,Z1776⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3489,Z7668,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7676,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R (R Z5364 u26 26) u90 90),Z1789,Z1789⟩,⟨Z2611,(R Z6650 u64 64),Z2611,Z2611⟩⟩,⟨⟨Z175,Z3793,Z7835,Z175⟩,⟨(R u117 Z1067 117),(R (R Z4992 u15 15) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5524,Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R Z7000 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4113 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5111,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2149 46),Z5730,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2930 121),(R Z7292 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4310 u26 26) u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1546 78),(R Z5256 u87 87),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 (R u46 Z2351 46) 48),Z6090,(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨Z3237,(R Z7487 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,Z7702,(R u65 Z26 65)⟩,⟨Z924,(R Z4727 u124 124),Z924,Z924⟩,⟨(R u4 Z1827 4),(R (R Z5386 u26 26) u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z6767,Z2667,Z2667⟩⟩,⟨⟨(R Z249 u14 14),Z3840,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1107,(R (R Z5017 u15 15) u106 106),Z1107,Z1107⟩,⟨Z2007,(R Z5556 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2807 53),(R Z7081 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4186,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1372,Z5157,Z1372,Z1372⟩,⟨Z2220,(R Z5767 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2949 57),(R Z7391 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4392,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1598,(R (R Z5282 u87 87) u124 124),Z1598,Z1598⟩,⟨Z2413,Z6266,Z2413,Z2413⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7569,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7743,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R (R (R Z4938 u15 15) u26 26) u90 90),Z970,Z970⟩,⟨(R u68 Z1863 68),(R (R Z5410 u26 26) u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,(R Z6838 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z304,Z3880,Z304,Z304⟩,⟨Z1127,(R Z5053 u15 15),Z1127,Z1127⟩,⟨Z2030,(R Z5666 u106 106),Z2030,Z2030⟩,⟨Z2859,(R Z7171 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z543,(R Z4240 u87 87),Z543,Z543⟩,⟨(R u32 Z1399 32),(R (R (R Z5193 u26 26) u87 87) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,Z5795,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z7432,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z739,Z4512,Z739,Z739⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5316 u26 26) u90 90),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2451 u112 112),Z6382,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3373,Z7620,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,Z7788,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z4957 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z5469 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6941,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4059 u15 15) u26 26) u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),(R (R Z5077 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2072,(R Z5699 u124 124),Z2072,Z2072⟩,⟨Z2904,Z7238,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4278 u26 26) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R Z5218 u87 87),Z1473,Z1473⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5861 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7456,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z755,(R (R Z4580 u106 106) u124 124),Z755,Z755⟩,⟨Z1738,(R (R Z5335 u26 26) u90 90),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6562,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z7650,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R Z7681 u64 64),(R u1 Z13 1)⟩,⟨(R Z885 u26 26),(R Z4684 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1802,(R (R Z5369 u26 26) u90 90),Z1802,Z1802⟩,⟨Z2635,(R Z6669 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z187 1),Z3803,(R Z7842 u64 64),(R u1 Z187 1)⟩,⟨Z1081,(R Z5000 u15 15),Z1081,Z1081⟩,⟨(R Z1974 u110 110),Z5534,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2763 53),Z7025,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4122 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R Z5135 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R Z5750 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z7306 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4332 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1555 32),(R Z5263 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u46 Z2359 46) 48),Z6110,(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨Z3246,Z7510,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R Z7717 u64 64),(R u65 Z30 65)⟩,⟨Z940,(R Z4907 u15 15),Z940,Z940⟩,⟨(R u4 Z1834 4),(R (R Z5391 u26 26) u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z6790,Z2677,Z2677⟩⟩,⟨⟨(R Z254 u14 14),Z3860,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1114,(R Z5021 u15 15),Z1114,Z1114⟩,⟨Z2012,Z5564,Z2012,Z2012⟩,⟨(R u53 Z2817 53),(R Z7117 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4196 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,Z5164,Z1377,Z1377⟩,⟨Z2224,(R Z5777 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7411,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4416,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5289 u87 87) u124 124),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2439,Z6298,Z2439,Z2439⟩,⟨Z3323,Z7578,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,Z7756,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4943 u15 15) u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5414 u26 26) u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z6868 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z322,Z3884,Z322,Z322⟩,⟨Z1137,(R Z5061 u87 87),Z1137,Z1137⟩,⟨(R u48 Z2038 48),(R Z5670 u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2883 u64 64),Z7190,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4252 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1418 u26 26),(R (R (R Z5199 u26 26) u87 87) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u48 Z2243 48),(R Z5814 u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z3040 121),Z7438,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z743,Z4536,Z743,Z743⟩,⟨(R u1 Z1663 1),(R (R Z5321 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z6462,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3380,(R Z7631 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,(R Z7802 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4963 u15 15) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1925,Z5476,Z1925,Z1925⟩,⟨(R u117 Z2745 117),Z6961,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4074 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,(R (R Z5082 u26 26) u90 90),Z1224,Z1224⟩,⟨(R Z2081 u112 112),Z5707,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2908,(R Z7256 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4284 u26 26) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z5223 u87 87),Z1496,Z1496⟩,⟨(R u46 Z2299 46),Z5871,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3197,Z7466,Z3197,Z3197⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4600,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1761,(R (R Z5339 u26 26) u90 90),Z1761,Z1761⟩,⟨Z2560,(R Z6600 u64 64),Z2560,Z2560⟩,⟨Z3428,Z7657,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,Z7688,(R u1 Z17 1)⟩,⟨Z897,Z4696,Z897,Z897⟩,⟨Z1813,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1813,Z1813⟩,⟨Z2649,(R Z6686 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1093,(R Z5004 u15 15),Z1093,Z1093⟩,⟨Z1981,(R Z5542 u106 106),Z1981,Z1981⟩,⟨(R u117 Z2783 117),(R Z7035 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4128 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5143,Z1347,Z1347⟩,⟨Z2198,(R (R Z5758 u106 106) u124 124),Z2198,Z2198⟩,⟨(R u121 Z2940 121),Z7348,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z651,Z4352,Z651,Z651⟩,⟨(R u32 Z1562 32),(R (R Z5269 u87 87) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3259,(R Z7530 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7724,(R u65 Z34 65)⟩,⟨Z945,(R (R Z4922 u15 15) u87 87),Z945,Z945⟩,⟨(R u68 Z1848 68),(R (R Z5395 u26 26) u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,Z6820,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z268 78),Z3866,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1118,(R Z5028 u15 15),Z1118,Z1118⟩,⟨Z2021,Z5583,Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z7129,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z526,(R Z4212 u87 87),Z526,Z526⟩,⟨Z1387,Z5170,Z1387,Z1387⟩,⟨Z2230,(R Z5782 u106 106),Z2230,Z2230⟩,⟨(R u57 Z3002 57),Z7423,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4478,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1609 32),(R Z5306 u87 87),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2443,Z6322,Z2443,Z2443⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,(R Z7767 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4948 u15 15) u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1887 53),Z5430,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2726 53),(R Z6882 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z332 u87 87),Z3914,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1153,(R Z5065 u87 87),Z1153,Z1153⟩,⟨(R u48 Z2050 48),Z5681,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2893,Z7200,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4260 u26 26) u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R (R Z5206 u26 26) u87 87) u90 90),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u48 Z2249 48),Z5826,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3074 u64 64),(R Z7443 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z747,Z4548,Z747,Z747⟩,⟨(R u65 Z1698 65),(R (R Z5325 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 (R u46 Z2465 46) 48),(R Z6492 u64 64),(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,Z7820,(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R Z4968 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1936,Z5484,Z1936,Z1936⟩,⟨(R u117 Z2751 117),Z6973,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4088 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5087 u26 26) u90 90),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2095 57),(R (R Z5714 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R Z7271 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z619,(R (R Z4296 u26 26) u90 90),Z619,Z619⟩,⟨Z1500,(R Z5231 u87 87),Z1500,Z1500⟩,⟨Z2336,Z6022,Z2336,Z2336⟩,⟨(R Z3207 u110 110),Z7474,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4610 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1765,(R (R Z5355 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2585,Z6618,Z2585,Z2585⟩,⟨Z3445,Z7664,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7696 u64 64),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4716,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1817,(R (R (R (R Z5379 u26 26) u90 90) u106 106) u124 124),Z1817,Z1817⟩,⟨Z2662,(R Z6710 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z218 65),Z3832,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1102,(R Z5011 u15 15),Z1102,Z1102⟩,⟨Z1990,(R Z5549 u106 106),Z1990,Z1990⟩,⟨(R u117 Z2787 117),Z7070,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z436,Z4172,Z436,Z436⟩,⟨Z1364,(R Z5153 u106 106),Z1364,Z1364⟩,⟨Z2213,(R Z5763 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2945 121),(R Z7369 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4368,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1571,(R (R Z5275 u87 87) u106 106),Z1571,Z1571⟩,⟨(R u48 Z2406 48),Z6226,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3292,(R Z7560 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R Z7732 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z4928 u15 15) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1857 68),(R (R (R Z5405 u26 26) u90 90) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2704,Z6826,Z2704,Z2704⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1123,(R Z5042 u15 15),Z1123,Z1123⟩,⟨Z2026,Z5658,Z2026,Z2026⟩,⟨(R u117 Z2835 117),(R Z7151 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z535,(R Z4222 u87 87),Z535,Z535⟩,⟨Z1391,Z5185,Z1391,Z1391⟩,⟨Z2235,(R (R Z5787 u106 106) u124 124),Z2235,Z2235⟩,⟨(R u57 Z3012 57),Z7427,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z735,Z4496,Z735,Z735⟩,⟨(R u32 Z1617 32),(R (R Z5311 u87 87) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2447,Z6342,Z2447,Z2447⟩,⟨Z3355,Z7599,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,Z7779,(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R Z4952 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z5451 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R Z6916 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4052 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),(R Z5072 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2060,Z5685,Z2060,Z2060⟩,⟨Z2899,(R Z7226 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4273 u26 26) u90 90) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R (R Z5212 u87 87) u106 106),Z1450,Z1450⟩,⟨(R u48 Z2261 48),(R Z5835 u124 124),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7450,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z751,(R Z4560 u106 106),Z751,Z751⟩,⟨Z1726,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1726,Z1726⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6530 u64 64),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3415,(R Z7642 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R Z7826 u64 64),(R u68 Z171 68)⟩,⟨Z1044,(R Z4975 u15 15),Z1044,Z1044⟩,⟨(R u46 Z1942 46),Z5499,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2755 53),Z6980,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4104 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z5103,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7282 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4303 u26 26) u90 90) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1515 32),(R Z5247 u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2346 u110 110),Z6066,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3232 u64 64),Z7480,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,(R (R (R Z5360 u26 26) u90 90) u124 124),Z1777,Z1777⟩,⟨Z2605,Z6634,Z2605,Z2605⟩,⟨Z3491,Z7670,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R Z7677 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4648,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R (R Z5365 u26 26) u90 90),Z1790,Z1790⟩,⟨Z2613,Z6654,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3794,(R Z7836 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4994 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),(R Z5529 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2760 53),(R Z7008 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4116 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5112 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5731,Z2151,Z2151⟩,⟨(R u121 Z2932 121),Z7295,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4312 u26 26) u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5257 u87 87),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u46 Z2353 46),(R Z6098 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3243,(R Z7488 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7704 u64 64),(R u65 Z27 65)⟩,⟨Z928,Z4732,Z928,Z928⟩,⟨(R u4 Z1828 4),(R (R (R Z5387 u26 26) u90 90) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R Z6778 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z250 u14 14),Z3854,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1108,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1108,Z1108⟩,⟨Z2008,Z5557,Z2008,Z2008⟩,⟨(R u53 Z2808 53),Z7087,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4188,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1373,Z5161,Z1373,Z1373⟩,⟨Z2221,(R Z5774 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2951 57),(R Z7396 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4400,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5283 u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2415,Z6274,Z2415,Z2415⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,(R Z7747 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4940 u15 15) u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R (R Z5411 u26 26) u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u124 124),(R Z6847 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z306 u15 15),Z3881,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1128,(R (R Z5054 u15 15) u124 124),Z1128,Z1128⟩,⟨Z2031,(R Z5667 u106 106),Z2031,Z2031⟩,⟨Z2878,(R Z7172 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z544,(R (R Z4243 u87 87) u124 124),Z544,Z544⟩,⟨(R u32 Z1401 32),(R (R (R Z5194 u26 26) u87 87) u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2240,(R Z5808 u124 124),Z2240,Z2240⟩,⟨(R u121 Z3037 121),(R Z7433 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z740,(R Z4516 u106 106),Z740,Z740⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R (R Z5317 u26 26) u90 90) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2452 u112 112),Z6394,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3375,(R Z7622 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3716,(R Z7790 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z4958 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R (R Z5470 u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6943,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4060 u15 15) u26 26) u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R (R (R Z5078 u26 26) u90 90) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2077 u112 112),Z5700,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2905,Z7242,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4281 u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R (R Z5219 u87 87) u124 124),Z1476,Z1476⟩,⟨(R (R Z2293 u112 112) u124 124),Z5864,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7458,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z756,(R Z4584 u106 106),Z756,Z756⟩,⟨Z1744,(R (R Z5336 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7651 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7685,(R u1 Z14 1)⟩,⟨Z887,Z4688,Z887,Z887⟩,⟨Z1803,(R (R (R Z5370 u26 26) u90 90) u124 124),Z1803,Z1803⟩,⟨Z2639,(R Z6670 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7847 u64 64),(R u65 Z202 65)⟩,⟨Z1087,(R Z5001 u15 15),Z1087,Z1087⟩,⟨(R Z1975 u110 110),Z5536,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2780 117),(R Z7026 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨Z2193,(R Z5751 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2937 121),Z7340,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4336,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1557 32),(R (R Z5265 u87 87) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 (R u46 Z2360 46) 48),Z6130,(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨Z3247,(R Z7511 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7718,(R u65 Z31 65)⟩,⟨Z941,(R Z4917 u15 15),Z941,Z941⟩,⟨(R u4 Z1836 4),(R (R Z5392 u26 26) u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,Z6791,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z262 78),Z3861,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1115,(R Z5025 u15 15),Z1115,Z1115⟩,⟨Z2013,Z5565,Z2013,Z2013⟩,⟨(R u53 Z2818 53),Z7120,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z517,(R Z4200 u87 87),Z517,Z517⟩,⟨Z1378,Z5167,Z1378,Z1378⟩,⟨Z2225,(R Z5779 u106 106),Z2225,Z2225⟩,⟨Z2999,Z7417,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4420,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5290 u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2440,Z6302,Z2440,Z2440⟩,⟨Z3331,Z7579,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,(R Z7758 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4944 u15 15) u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),(R Z6873 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3885,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1141,(R Z5062 u87 87),Z1141,Z1141⟩,⟨(R u48 Z2044 48),(R Z5671 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2884 u64 64),Z7196,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4254 u26 26) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R (R Z5200 u26 26) u87 87) u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2245,(R Z5815 u124 124),Z2245,Z2245⟩,⟨(R u121 Z3041 121),Z7439,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z744,Z4538,Z744,Z744⟩,⟨(R u65 Z1689 65),(R (R Z5322 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2459 48),Z6482,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3382,(R Z7632 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R Z7807 u64 64),(R u68 Z164 68)⟩,⟨Z1018,(R Z4964 u15 15),Z1018,Z1018⟩,⟨Z1928,(R Z5478 u124 124),Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z6964,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4076 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5084 u26 26) u90 90),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2082 u112 112),(R Z5708 u106 106),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2909,Z7259,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4289 u26 26) u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R (R Z5225 u87 87) u106 106),Z1497,Z1497⟩,⟨(R u46 Z2304 46),Z5998,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3199,(R Z7467 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4604,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1762 u106 106),(R (R Z5352 u26 26) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,⟨Z3430,Z7658,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7691,(R u1 Z18 1)⟩,⟨(R Z911 u90 90),(R Z4698 u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1814,(R (R (R Z5376 u26 26) u90 90) u106 106),Z1814,Z1814⟩,⟨Z2659,Z6702,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1097,(R Z5008 u15 15),Z1097,Z1097⟩,⟨Z1982,(R Z5543 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2784 117),(R Z7036 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4148,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5148 u106 106),Z1349,Z1349⟩,⟨Z2207,(R Z5759 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z7352 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4356,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1564,(R (R Z5272 u87 87) u106 106),Z1564,Z1564⟩,⟨(R u48 Z2402 48),Z6174,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,(R Z7538 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7725,Z35⟩,⟨Z952,(R (R Z4923 u15 15) u87 87),Z952,Z952⟩,⟨(R u68 Z1851 68),(R (R Z5396 u26 26) u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6821,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z269 78),Z3868,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1119,(R Z5032 u15 15),Z1119,Z1119⟩,⟨Z2022,(R Z5584 u124 124),Z2022,Z2022⟩,⟨(R u53 Z2822 53),Z7132,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z529,(R (R Z4216 u87 87) u106 106),Z529,Z529⟩,⟨Z1388,Z5171,Z1388,Z1388⟩,⟨Z2232,(R (R Z5783 u106 106) u124 124),Z2232,Z2232⟩,⟨(R u57 Z3003 57),Z7424,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z732,Z4480,Z732,Z732⟩,⟨(R u32 Z1611 32),(R Z5308 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2444,Z6326,Z2444,Z2444⟩,⟨Z3351,(R Z7587 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R Z7768 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R (R Z4949 u15 15) u26 26) u90 90) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z5443,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R Z6883 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,⟨Z1182,(R Z5069 u87 87),Z1182,Z1182⟩,⟨Z2053,Z5682,Z2053,Z2053⟩,⟨Z2894,(R Z7201 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4266 u26 26) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5207 u26 26) u87 87) u90 90),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2253 48),(R Z5829 u124 124),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3075 u64 64),Z7444,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z748,Z4552,Z748,Z748⟩,⟨(R u65 Z1700 65),(R (R Z5326 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 (R u46 Z2467 46) 48),Z6502,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,⟨Z3390,Z7638,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,Z7821,(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),(R (R Z4969 u15 15) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,(R Z5485 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6976,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4090 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5090,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),(R Z5715 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),Z7275,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4298 u26 26) u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1502 32),(R (R Z5232 u87 87) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2342 u110 110),(R Z6026 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3208 u110 110),Z7476,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z811,(R Z4612 u124 124),Z811,Z811⟩,⟨Z1770,(R (R Z5357 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2600,Z6622,Z2600,Z2600⟩,⟨Z3446,(R Z7666 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,Z7698,(R u65 Z23 65)⟩,⟨(R Z916 u90 90),Z4718,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1818,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1818,Z1818⟩,⟨Z2663,(R Z6730 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1103,(R (R Z5012 u15 15) u106 106),Z1103,Z1103⟩,⟨Z1995,(R Z5550 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2788 117),Z7076,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,Z4176,Z440,Z440⟩,⟨Z1368,(R (R Z5154 u106 106) u124 124),Z1368,Z1368⟩,⟨Z2215,(R Z5764 u106 106),Z2215,Z2215⟩,⟨Z2946,(R Z7376 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z684 78),Z4380,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1591,(R (R Z5276 u87 87) u106 106),Z1591,Z1591⟩,⟨(R u48 Z2407 48),Z6234,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7566 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3616,Z7735,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R (R Z4933 u15 15) u87 87),Z967,Z967⟩,⟨(R u68 Z1859 68),(R (R Z5406 u26 26) u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2705,Z6827,Z2705,Z2705⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨Z1124,(R (R Z5044 u15 15) u124 124),Z1124,Z1124⟩,⟨Z2027,(R Z5660 u124 124),Z2027,Z2027⟩,⟨(R u117 Z2843 117),(R Z7157 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z538,(R Z4224 u87 87),Z538,Z538⟩,⟨Z1392,Z5188,Z1392,Z1392⟩,⟨Z2236,(R Z5788 u106 106),Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z7428,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z736,Z4500,Z736,Z736⟩,⟨(R u32 Z1618 32),(R Z5312 u87 87),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2448 u112 112),(R Z6346 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,(R Z7781 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R Z4954 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z5452,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),(R Z6931 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4056 u15 15) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R (R Z5073 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2062,Z5686,Z2062,Z2062⟩,⟨Z2901,Z7229,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,(R Z5213 u87 87),Z1469,Z1469⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5836 u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7451,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z752,(R Z4568 u106 106),Z752,Z752⟩,⟨Z1729,(R (R Z5331 u26 26) u90 90),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6538,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z7646,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R Z7831 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4977 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨(R u53 Z2756 53),(R Z6981 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4108 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),(R Z5105 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z5722 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7284,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4304 u26 26) u90 90) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1534 78),(R Z5250 u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R Z3233 u64 64),Z7481,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4638 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R (R Z5361 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2607,Z6642,Z2607,Z2607⟩,⟨Z3493,(R Z7672 u64 64),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32262 ok32262)
