import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s19932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112162668904506) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 7674584201973245181964) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 999903577189630012) (lf 1712209) (lf 1712209)) (lf 2089201)) (node (node (lf 1006739467) (lf 1022398488668962828) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 7674674275065304383502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122610379350227) (lf 3547567)) (node (node (lf 12147925139) (lf 1022413882771505178) (lf 12147925139) (lf 12147925139)) (node (lf 8523341883) (lf 8191183113528157863958) (lf 8523341883) (lf 8523341883)) (lf 130307766132933) (lf 131948911968263)) (node (node (lf 4228128791) (lf 1022439173552586808) (lf 4228128791) (lf 4228128791)) (node (lf 14564270279) (lf 8191246169420499304480) (lf 14564270279) (lf 14564270279)) (lf 9298240007367613317292) (lf 918829986595913774))) (node (node (node (lf 1597579) (lf 119860458373196) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 8191210129628363997196) (lf 3959791659) (lf 3959791659)) (node (lf 132505178579089) (lf 999920076306759742) (lf 132505178579089) (lf 132505178579089)) (lf 3326217)) (node (node (lf 9887797121270329483268) (lf 1130525561656688652) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 7010438369321756573716) (lf 16174686381) (lf 16174686381)) (lf 16980386013) (lf 3539291)) (node (node (lf 3825410071) (lf 1022408385615937568) (lf 3825410071) (lf 3825410071)) (node (lf 1564833) (lf 990910675344359446) (lf 1564833) (lf 1564833)) (lf 135805189808295) (lf 14630838362)) (node (node (lf 1318945) (lf 1022439173955239998) (lf 1318945) (lf 1318945)) (node (lf 1794251) (lf 855774093315112996) (lf 1794251) (lf 1794251)) (lf 1974385) (lf 9372026949020989390894))) (node (node (node (lf 319495) (lf 15302574166) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 7231799294908138962958) (lf 33538393350157) (lf 33538393350157)) (node (lf 1540282755513507862) (lf 8560289168072744091736) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3211553)) (node (node (lf 2214731791) (lf 1130525561790906382) (lf 2214731791) (lf 2214731791)) (node (lf 99517749035156) (lf 7674539171474529533974) (lf 99517749035156) (lf 99517749035156)) (lf 15101321431) (lf 3252619)) (node (node (lf 14564139161) (lf 1022413883442593828) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 7674701303260138422298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080992018976014504) (lf 2064517)) (node (node (lf 10773096719422698307588) (lf 1130525566220091472) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510062301325) (lf 990893084231794726) (lf 121510062301325) (lf 121510062301325)) (lf 2056439) (lf 14631207002))) (node (node (node (lf 598057) (lf 15302656096) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 6789122473134578204686) (lf 26941189316623) (lf 26941189316623)) (lf 1777753) (lf 3260721)) (node (node (lf 14027202705) (lf 1022405086409916438) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 6789140491931134230550) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15101321433) (lf 11543085063)) (node (node (lf 14832328853) (lf 1044959919260631078) (lf 14832328853) (lf 14832328853)) (node (lf 127008023044291) (lf 990888685782564896) (lf 127008023044291) (lf 127008023044291)) (lf 2056395) (lf 9371783753541599313964)) (node (node (lf 88859811084653856798556166) (lf 5682272791614206427148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382927) (lf 7674737344151785357360) (lf 14027382927) (lf 14027382927)) (lf 2089211) (lf 13690830902)))) (node (node (node (node (lf 155659) (lf 119859250413626) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 990883186882166796) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632368042000) (lf 120960775290940) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1974497)) (node (node (lf 10403029131) (lf 1022407284762116108) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 7674701296663068655630) (lf 1450033) (lf 1450033)) (lf 122610245066907) (lf 3342663)) (node (node (lf 3691192343) (lf 1130507970409906202) (lf 3691192343) (lf 3691192343)) (node (lf 8523341871) (lf 7674701301061115166742) (lf 8523341871) (lf 8523341871)) (lf 1062977070778040516) (lf 12483354682)) (node (node (lf 6375858209) (lf 124807723647036) (lf 6375858209) (lf 6375858209)) (node (lf 15638012101) (lf 8191327234213792120864) (lf 15638012101) (lf 15638012101)) (lf 8523735143) (lf 8264979110216524578862))) (node (node (node (lf 7158066364012550996100) (lf 131955086458956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 990906276626694156) (lf 12550774955) (lf 12550774955)) (node (lf 14430134419) (lf 990906280519008326) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 13758505101) (lf 1022401787338113038) (lf 13758505101) (lf 13758505101)) (node (lf 12550840499) (lf 990879888884105236) (lf 12550840499) (lf 12550840499)) (lf 53332690034775) (lf 3514795)) (node (node (lf 5972893717) (lf 1022421579755667488) (lf 5972893717) (lf 5972893717)) (node (lf 1450145) (lf 6493974574551758274586) (lf 1450145) (lf 1450145)) (lf 9076870067985174806694) (lf 138553498591328)) (node (node (lf 1319057) (lf 1022435875822960708) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 7969849213937586257956) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824) (lf 1474614))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 990874390923231246) (lf 97318390243469) (lf 97318390243469)) (lf 135804653084887) (lf 3195173)) (node (node (lf 3288473613) (lf 1022408384810631188) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 8559982887014198624278) (lf 31339772698647) (lf 31339772698647)) (lf 17114587351) (lf 3416479)) (node (node (lf 12550627475) (lf 1022431475628900388) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 8560145018799807512602) (lf 1630279) (lf 1630279)) (lf 1630363545496010794) (lf 139654889267326)) (node (node (lf 125906229469349) (lf 1022439175700070488) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886822541) (lf 8191210143922015158310) (lf 130305886822541) (lf 130305886822541)) (lf 2056419) (lf 1144037462735044704))) (node (node (node (lf 1384583) (lf 16913268832) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 7674566188674247294990) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 123159866687688) (lf 3211577)) (node (node (lf 1812111379) (lf 1022425977131155478) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 990883187553255446) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123709890961569) (lf 837765192095219719)) (node (node (lf 14832377997) (lf 1022431476434206768) (lf 14832377997) (lf 14832377997)) (node (lf 4899528773) (lf 855771894291857440) (lf 4899528773) (lf 4899528773)) (lf 1941613) (lf 117659287601196)) (node (node (lf 783718705347707014) (lf 7010438364923710062604) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14966939847) (lf 990910677089189936) (lf 14966939847) (lf 14966939847)) (lf 2089087) (lf 14362001462)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954898024021098554) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 7969786150348663422988) (lf 11879653541) (lf 11879653541)) (node (lf 15101206733) (lf 8191237178713918963774) (lf 15101206733) (lf 15101206733)) (lf 3514795)) (node (node (lf 11476787339) (lf 124803965485068) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 8560145012202737745934) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9224371956933029609626) (lf 3342673)) (node (node (lf 84023517546404981246148614) (lf 1130517866014703642) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325167) (lf 8560145016600784257046) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 1008918475777507404)) (node (node (lf 4228079631) (lf 124809468690492) (lf 4228079631) (lf 4228079631)) (node (lf 8560262142083443769540) (lf 7010510435711887654948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1974511) (lf 112161863598126))) (node (node (node (lf 565253) (lf 1026940576169934934) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 1044956069225103372) (lf 11745452171) (lf 11745452171)) (node (lf 5973254165) (lf 999920076843630662) (lf 5973254165) (lf 5973254165)) (lf 3195157)) (node (node (lf 3154255887) (lf 1022413881966198798) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 8191210134026410508308) (lf 12550824083) (lf 12550824083)) (lf 6510338135) (lf 3457387)) (node (node (lf 10268893333) (lf 1022431475360464928) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 7969714100451206758426) (lf 13624713411) (lf 13624713411)) (lf 132506789404901) (lf 1867909)) (node (node (lf 11208532131) (lf 1022431477910601798) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 990910676283883556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175177937) (lf 138550948823098))) (node (node (node (lf 204807) (lf 9371954915616207143002) (lf 204807) (lf 204807)) (node (lf 1062946280693907620) (lf 6493947546356924235790) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 135804653068439) (lf 3162407)) (node (node (lf 5436219409) (lf 1022421578950361108) (lf 5436219409) (lf 5436219409)) (node (lf 1405154423445192728) (lf 7010483406417541988374) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 53332690018337) (lf 3441023)) (node (node (lf 14698373275) (lf 1022413883576811558) (lf 14698373275) (lf 14698373275)) (node (lf 12027736542807803314182) (lf 6493992592248802672672) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941707) (lf 9371729710346070769708)) (node (node (lf 8412526037914533249156) (lf 138003609256030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 990910676418101286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763) (lf 2064564))) (node (node (node (lf 1253521) (lf 16107995248) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 8560009904213916385294) (lf 131403519221903) (lf 131403519221903)) (lf 1008925627905540248) (lf 3391803)) (node (node (lf 10403111059) (lf 124809334931478) (lf 10403111059) (lf 10403111059)) (node (lf 173726931304492) (lf 7674638250666331865110) (lf 173726931304492) (lf 173726931304492)) (lf 123709622460577) (lf 12080037895)) (node (node (lf 120957017735308) (lf 1130525564072607792) (lf 120957017735308) (lf 120957017735308)) (node (lf 5436416069) (lf 999887084515196960) (lf 5436416069) (lf 5436416069)) (lf 16175177933) (lf 9371927868729675431980)) (node (node (lf 1035923583015338118) (lf 6051252709085342334988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040648847) (lf 8191210153817619808312) (lf 16040648847) (lf 16040648847)) (lf 1720444884026638398) (lf 1144037459110920246)))) (node (node (node (node (lf 1204359) (lf 16912957498) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 936825693676208140) (lf 15637815465) (lf 15637815465)) (node (lf 16175079633) (lf 990906279982137406) (lf 16175079633) (lf 16175079633)) (lf 3211529)) (node (node (lf 7453250302387237781643) (lf 1022431474018287628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 999920073085534222) (lf 11879702673) (lf 11879702673)) (lf 139103053766861) (lf 3359067)) (node (node (lf 117657878806662) (lf 1022439171539320858) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819308705) (lf 990900779739562006) (lf 12819308705) (lf 12819308705)) (lf 1612349146650951718) (lf 138552156414028)) (node (node (lf 6375530511) (lf 1022431477373730878) (lf 6375530511) (lf 6375530511)) (node (lf 13758980291) (lf 8191147092427720228900) (lf 13758980291) (lf 13758980291)) (lf 16040911023) (lf 123156980039726))) (node (node (node (lf 1613957) (lf 1026943874704867414) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 6493929531958414721038) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 999920077514719312) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 11745222795) (lf 1022425976594284558) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 5903651740395191353366) (lf 101716973625493) (lf 101716973625493)) (lf 8523604059) (lf 3408241)) (node (node (lf 12416393365) (lf 1022439171941974048) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 8191147086930162090010) (lf 1613893) (lf 1613893)) (lf 1080992019110461608) (lf 138553901244518)) (node (node (lf 12013854883) (lf 1130522267685158992) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 6789194543922755797030) (lf 112713566560397) (lf 112713566560397)) (lf 16175145137) (lf 1008923976355545174))) (node (node (node (lf 335889) (lf 131956025983066) (lf 335889) (lf 335889)) (node (lf 1062946280693858444) (lf 990876589946519566) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9076798002144061571222) (lf 3457327)) (node (node (lf 14026940559) (lf 1022435872601735188) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 7969714098252183502870) (lf 101716906541208) (lf 101716906541208)) (lf 1585320401457315872) (lf 98967589584903)) (node (node (lf 10805797013) (lf 1022425978204897318) (lf 10805797013) (lf 10805797013)) (node (lf 14430052551) (lf 792721499374354464) (lf 14430052551) (lf 14430052551)) (lf 1958091) (lf 125356406571052)) (node (node (lf 56628003282983) (lf 6493893502061884063756) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027415751) (lf 120958090706992) (lf 14027415751) (lf 14027415751)) (lf 17114783959) (lf 12482723894))) (node (node (node (lf 1646745) (lf 16913399920) (lf 1646745) (lf 1646745)) (node (lf 105015105872015) (lf 7674638246268285353998) (lf 105015105872015) (lf 105015105872015)) (lf 190221820583962) (lf 3277117)) (node (node (lf 14161240211) (lf 1022405086678351898) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 7010591492808599076886) (lf 34638576148527) (lf 34638576148527)) (lf 1876195) (lf 16912908423)) (node (node (lf 2214813711) (lf 1022424879901212728) (lf 2214813711) (lf 2214813711)) (node (lf 7047094345) (lf 990896382364074016) (lf 7047094345) (lf 7047094345)) (lf 15906676909) (lf 16912842796)) (node (node (lf 3825541159) (lf 990879888347234316) (lf 3825541159) (lf 3825541159)) (node (lf 1071971074081079438) (lf 999920075904106552) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17114718399) (lf 2064438))))) (node (node (node (node (node (lf 90119) (lf 9371864826031473524794) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 7969732107153134878732) (lf 3825606697) (lf 3825606697)) (node (lf 62127843418185) (lf 972891874627551292) (lf 62127843418185) (lf 62127843418185)) (lf 2089185)) (node (node (lf 1812045835) (lf 1022399588180606988) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 8191183109130111352846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 122610379350171) (lf 3162439)) (node (node (lf 12147957909) (lf 1022418280818081818) (lf 12147957909) (lf 12147957909)) (node (lf 4228309039) (lf 8560117995003019984918) (lf 4228309039) (lf 4228309039)) (lf 130307766132901) (lf 16912539702)) (node (node (lf 6375612439) (lf 1130525564609478712) (lf 6375612439) (lf 6375612439)) (node (lf 15638012103) (lf 990906277968871456) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 981880382318624814))) (node (node (node (lf 1335443) (lf 123158993305676) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 7674728317161321299980) (lf 3959808043) (lf 3959808043)) (node (lf 8855446076609772716176) (lf 7674737355146901635140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3195149)) (node (node (lf 11610988683) (lf 1044959917515800588) (lf 11610988683) (lf 11610988683)) (node (lf 16174686377) (lf 7969669061156398088212) (lf 16174686377) (lf 16174686377)) (lf 16980353229) (lf 3318163)) (node (node (lf 5972893719) (lf 1022413883174158368) (lf 5972893719) (lf 5972893719)) (node (lf 12416589985) (lf 8191327228716233981974) (lf 12416589985) (lf 12416589985)) (lf 9076870068535266394310) (lf 125359358738439)) (node (node (lf 6509830161) (lf 1130525565012131902) (lf 6509830161) (lf 6509830161)) (node (lf 1663115) (lf 936838887815741476) (lf 1663115) (lf 1663115)) (lf 62129454063665) (lf 16912859182))) (node (node (node (lf 581639) (lf 1144039664040001622) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 7305586271203111387150) (lf 33538124849165) (lf 33538124849165)) (node (lf 1540282755446259734) (lf 1044957174105440350) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3244321)) (node (node (lf 3288473615) (lf 1044959917650018318) (lf 3288473615) (lf 3288473615)) (node (lf 101167217803412) (lf 7969687076654419230742) (lf 101167217803412) (lf 101167217803412)) (lf 14967070935) (lf 3449251)) (node (node (lf 7969822190145161576596) (lf 1022418281489170468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026930679425286276) (lf 7969849208440028119066) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 893003) (lf 2064391)) (node (node (lf 99517413499043) (lf 1044959922079203408) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323533) (lf 8560118003799113007142) (lf 130306155323533) (lf 130306155323533)) (lf 2023651) (lf 1144034164200161370))) (node (node (node (lf 79791760605869320014184452) (lf 1144039664711090272) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 720654009731645454) (lf 34637904994319) (lf 34637904994319)) (lf 6510288983) (lf 3309873)) (node (node (lf 7674638256168252850316) (lf 1022408384944848918) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015911211163) (lf 7010501420816051503126) (lf 105015911211163) (lf 105015911211163)) (lf 15101321425) (lf 138550008184839)) (node (node (lf 14832328845) (lf 1022418282294476848) (lf 14832328845) (lf 14832328845)) (node (lf 15503909063) (lf 8191147090228696973344) (lf 15503909063) (lf 15503909063)) (lf 2056363) (lf 112161729380396)) (node (node (lf 88859811120682653817520134) (lf 5903633720499123699724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040845521) (lf 7969930285327948841008) (lf 16040845521) (lf 16040845521)) (lf 2056411) (lf 138552155930678)))) (node (node (node (node (lf 286731) (lf 9371927876426256826426) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 7010555458514021908492) (lf 11879653543) (lf 11879653543)) (node (lf 12396716465226405969936) (lf 999917870841004092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 139654890127584)) (node (node (lf 11476770955) (lf 1022408384273760268) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 7969849201842958352398) (lf 62125695688749) (lf 62125695688749)) (lf 122610245001371) (lf 3457357)) (node (node (lf 5838675991) (lf 1022424877887946778) (lf 5838675991) (lf 5838675991)) (node (lf 11732696719070832541742) (lf 7969849206241004863510) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 1062977070778040484) (lf 138550948454458)) (node (node (lf 1812127759) (lf 124808529051708) (lf 1812127759) (lf 1812127759)) (node (lf 14564335817) (lf 999920074293493792) (lf 14564335817) (lf 14564335817)) (lf 7449927727) (lf 8855274920576303972398))) (node (node (node (lf 106501) (lf 16913104972) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 990910674673270796) (lf 11611234443) (lf 11611234443)) (node (lf 14698569923) (lf 8560226107782356140102) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 13758734477) (lf 1022405085873045518) (lf 13758734477) (lf 13758734477)) (node (lf 12148170915) (lf 7231862348601457147924) (lf 12148170915) (lf 12148170915)) (lf 69825498701915) (lf 3424615)) (node (node (lf 3825475609) (lf 1130507970812559392) (lf 3825475609) (lf 3825475609)) (node (lf 104465954111648) (lf 6789122479731647971354) (lf 104465954111648) (lf 104465954111648)) (lf 1908841) (lf 126459139104870)) (node (node (lf 1843361) (lf 124809335308356) (lf 1843361) (lf 1843361)) (node (lf 44535388872717) (lf 8191210142822503530532) (lf 44535388872717) (lf 44535388872717)) (lf 16175194321) (lf 139650057355318))) (node (node (node (lf 1630343) (lf 1144052858179534934) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 8191029986742780477454) (lf 130304007577765) (lf 130304007577765)) (lf 122610110881943) (lf 3227941)) (node (node (lf 5435957261) (lf 1022413882368851988) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 6493974572352735019030) (lf 34638307581975) (lf 34638307581975)) (lf 1144037465621479638) (lf 3359103)) (node (node (lf 14698111123) (lf 1022435873675477028) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 8191246166121964421146) (lf 56630687899719) (lf 56630687899719)) (lf 1958125) (lf 783720896786710572)) (node (node (lf 125906229502117) (lf 1130525566756962392) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960629901) (lf 8191246172719034187814) (lf 130306960629901) (lf 130306960629901)) (lf 2056403) (lf 1867956))) (node (node (node (lf 1646727) (lf 139653010145376) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 7969714093854136991758) (lf 97318524510351) (lf 97318524510351)) (lf 1008925627905540248) (lf 3227961)) (node (node (lf 10134659219) (lf 1022431474689376278) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998013082) (lf 8191102048734865047574) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101305041) (lf 1008901983103090734)) (node (node (lf 14832279693) (lf 1022435874480783408) (lf 14832279693) (lf 14832279693)) (node (lf 5436416071) (lf 936836688792485920) (lf 5436416071) (lf 5436416071)) (lf 7584194637) (lf 9371909854331165917228)) (node (node (lf 8486285992611741450374) (lf 8191029985643268849676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729743) (lf 8191327243009885143088) (lf 13624729743) (lf 13624729743)) (lf 210015244632158) (lf 1144031961552699446)))) (node (node (node (node (lf 1138821) (lf 15302344762) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 990888684440387596) (lf 12416524453) (lf 12416524453)) (node (lf 16174948557) (lf 8191246185913173721150) (lf 16174948557) (lf 16174948557)) (lf 3547567)) (node (node (lf 13624270987) (lf 1022421578413490188) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 990906276760911886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9224362949183415074970) (lf 3424599)) (node (node (lf 83573018345606) (lf 1022435873004388378) (lf 83573018345606) (lf 83573018345606)) (node (lf 140200551866543) (lf 8191237156723686408214) (lf 140200551866543) (lf 140200551866543)) (lf 57731273252903) (lf 125358016397319)) (node (node (lf 6375563279) (lf 138003608223804) (lf 6375563279) (lf 6375563279)) (node (lf 1663051) (lf 6789194542823244169252) (lf 1663051) (lf 1663051)) (lf 16175194287) (lf 9371864819434403758126))) (node (node (node (lf 1155205) (lf 119861129461846) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 5682272792713718054926) (lf 12550758563) (lf 12550758563)) (node (lf 729109) (lf 990910679236673616) (lf 729109) (lf 729109)) (lf 3227925)) (node (node (lf 3154239499) (lf 1022418280012775438) (lf 3154239499) (lf 3154239499)) (node (lf 837768498751226002) (lf 8191246162823429537812) (lf 837768498751226002) (lf 837768498751226002)) (lf 8523620447) (lf 3506539)) (node (node (lf 10805780631) (lf 1022435873407041568) (lf 10805780631) (lf 10805780631)) (node (lf 14161584323) (lf 990879889286758426) (lf 14161584323) (lf 14161584323)) (lf 128108608659657) (lf 1867911)) (node (node (lf 11476967587) (lf 1022435875957178438) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531337228) (lf 8191327236412815376420) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16175177905) (lf 1144016572014116922))) (node (node (node (lf 335879) (lf 15302606938) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 7010456380421731205134) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804116066455) (lf 3227943)) (node (node (lf 9731956877) (lf 1022424877485293588) (lf 9731956877) (lf 9731956877)) (node (lf 171527639466008) (lf 7231844335302459260950) (lf 171527639466008) (lf 171527639466008)) (lf 53332689952801) (lf 3473791)) (node (node (lf 120409073868947) (lf 1022418281623388198) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736550504451858438) (lf 7010501426313609642016) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1941675) (lf 918833291573428268)) (node (node (lf 8412526040113556504708) (lf 1044959923018727518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132620) (lf 8191327237512327004198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691) (lf 17047126142))) (node (node (node (lf 1384593) (lf 2064612) (lf 1384593) (lf 1384593)) (node (lf 105015105904807) (lf 7010501416418004992014) (lf 105015105904807) (lf 105015105904807)) (lf 123159866572952) (lf 3473723)) (node (node (lf 12013723795) (lf 1022439171270885398) (lf 12013723795) (lf 12013723795)) (node (lf 173726931304492) (lf 990888685111476246) (lf 173726931304492) (lf 173726931304492)) (lf 15101272225) (lf 117659824472069)) (node (node (lf 120956615032972) (lf 1044959919931719728) (lf 120956615032972) (lf 120956615032972)) (node (lf 5973286981) (lf 1044923081459990560) (lf 5973286981) (lf 5973286981)) (lf 16175177901) (lf 123156845821996)) (node (node (lf 1384489) (lf 6493974566855176880140) (lf 1384489) (lf 1384489)) (node (lf 16040845455) (lf 8191246182614638837816) (lf 16040845455) (lf 16040845455)) (lf 1720444884026638398) (lf 1867830)))) (node (node (node (node (lf 1597575) (lf 139650460008506) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 999876089398919180) (lf 15637881001) (lf 15637881001)) (node (lf 15101206673) (lf 8191291221909447508030) (lf 15101206673) (lf 15101206673)) (lf 3227913)) (node (node (lf 1155085) (lf 1022435872064864268) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 8560289127390813863950) (lf 16174686383) (lf 16174686383)) (lf 14832853197) (lf 3391835)) (node (node (lf 1253401) (lf 1130525562596212762) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 8191246163922941165590) (lf 1564857) (lf 1564857)) (lf 131407277777063) (lf 14362402902)) (node (node (lf 6375858199) (lf 1130517868430622782) (lf 6375858199) (lf 6375858199)) (node (lf 14698520779) (lf 8560081973902582349860) (lf 14698520779) (lf 14698520779)) (lf 2089199) (lf 9371954891426951331886))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 6789077437138304417806) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1044956073788506192) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 783705509597364358) (lf 1022431474152505358) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101167217918116) (lf 6493947550754970746902) (lf 101167217918116) (lf 101167217918116)) (lf 8523604055) (lf 3457393)) (node (node (lf 14563877013) (lf 1130525562998865952) (lf 14563877013) (lf 14563877013)) (node (lf 125907840311491) (lf 7010591495007622332442) (lf 125907840311491) (lf 125907840311491)) (lf 8855486620552901755048) (lf 16107233392)) (node (node (lf 12013887651) (lf 124809335406672) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 7010555472807673069606) (lf 121509793849485) (lf 121509793849485)) (lf 132506789224625) (lf 14362771542))) (node (node (node (lf 598033) (lf 16913219674) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 8191048001141289992206) (lf 1433647) (lf 1433647)) (lf 9076770979996205891734) (lf 3522863)) (node (node (lf 11879456909) (lf 1130525562193559572) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 990879889018322966) (lf 1531963) (lf 1531963)) (lf 1585320401457250336) (lf 918828887084204039)) (node (node (lf 10805797005) (lf 1022431475763118118) (lf 10805797005) (lf 10805797005)) (node (lf 15503794375) (lf 7010555469509138186272) (lf 15503794375) (lf 15503794375)) (lf 1958059) (lf 1144013272942362668)) (node (node (lf 56628003266595) (lf 7010402336126691033100) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966989003) (lf 999895880608219184) (lf 14966989003) (lf 14966989003)) (lf 16577781975) (lf 138550947823670))) (node (node (node (lf 1646761) (lf 139654083887216) (lf 1646761) (lf 1646761)) (node (lf 131404458745999) (lf 990888684574605326) (lf 131404458745999) (lf 131404458745999)) (lf 1558297154224209946) (lf 3309885)) (node (node (lf 7748434236364146507923) (lf 1130491477735243802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 7674674279463350894614) (lf 4228341815) (lf 4228341815)) (lf 1892579) (lf 139650057355271)) (node (node (lf 4228128795) (lf 1022431476971077688) (lf 4228128795) (lf 4228128795)) (node (lf 7047159881) (lf 8191210140623480274976) (lf 7047159881) (lf 7047159881)) (lf 16980484301) (lf 139649520484396)) (node (node (lf 7046766631) (lf 8191075021639542636556) (lf 7046766631) (lf 7046766631)) (node (lf 1071978771065159822) (lf 1044956072177893432) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 17114587327) (lf 17046683702))))) (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 8191093036038052151308) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192781) (lf 120960238354492) (lf 62128917192781) (lf 62128917192781)) (lf 2072817)) (node (node (lf 2885787659) (lf 1022401787203895308) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715618958) (lf 855761998687207438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 121510733439131) (lf 3211591)) (node (node (lf 810731505810817156) (lf 124804905009178) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216672815) (lf 855766396733718550) (lf 69823216672815) (lf 69823216672815)) (lf 128108474179749) (lf 139646432886791)) (node (node (lf 4228128783) (lf 1044959920468590648) (lf 4228128783) (lf 4228128783)) (node (lf 14027399365) (lf 8191291205416773091360) (lf 14027399365) (lf 14027399365)) (lf 8523751535) (lf 1008901980485500974))) (node (node (node (lf 1597587) (lf 15302492236) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 8560172032700990390284) (lf 11745468587) (lf 11745468587)) (node (lf 14698602707) (lf 999920076709412932) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 13758472331) (lf 1022398488803180558) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 6789122476433113088020) (lf 16174686353) (lf 16174686353)) (lf 1135030266232520908) (lf 3375457)) (node (node (lf 2214797333) (lf 1022418281220735008) (lf 2214797333) (lf 2214797333)) (node (lf 1515697) (lf 999920073622405142) (lf 1515697) (lf 1515697)) (lf 9076870068535266394278) (lf 15033475168)) (node (node (lf 1297089471455625232) (lf 1022425980218163268) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698504387) (lf 999889283538452516) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510992464) (lf 139649654702126))) (node (node (node (lf 1171591) (lf 126458199326806) (lf 1171591) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 7674521152677973508110) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 122610110882003) (lf 3277089)) (node (node (lf 5435957263) (lf 1022399588717477908) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930791) (lf 990876590483390486) (lf 34638441930791) (lf 34638441930791)) (lf 140202699612375) (lf 3187075)) (node (node (lf 1269787) (lf 124805576097828) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 990896381961420826) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 909355) (lf 2064519)) (node (node (lf 125906229436579) (lf 124809335472216) (lf 125906229436579) (lf 125906229436579)) (node (lf 130306960629957) (lf 7969849215037097885734) (lf 130306960629957) (lf 130306960629957)) (lf 2023635) (lf 15033860192))) (node (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 7010483402019495477262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12691792317210438467608) (lf 3326257)) (node (node (lf 1204243) (lf 1022413882503069718) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 8191093041535610290198) (lf 102816351084699) (lf 102816351084699)) (lf 15101321377) (lf 138550008930348)) (node (node (lf 10805747853) (lf 124806381404208) (lf 10805747853) (lf 10805747853)) (node (lf 8486466154191170060422) (lf 7969822190140798730272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1663147) (lf 8043744281021662281772)) (node (node (lf 96218610196643) (lf 6051207673089068548108) (lf 96218610196643) (lf 96218610196643)) (node (lf 14966988943) (lf 990906279042613296) (lf 14966988943) (lf 14966988943)) (lf 2056379) (lf 1144026463994478646)))) (node (node (node (node (lf 548875) (lf 1026943872825819194) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 7231916387398939181068) (lf 12416524455) (lf 12416524455)) (node (lf 12396716473473078722576) (lf 122060555403324) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3162371)) (node (node (lf 13624254603) (lf 1022413881831981068) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 990896381156114446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9224371956933029675210) (lf 3244369)) (node (node (lf 5838659603) (lf 1022425977399590938) (lf 5838659603) (lf 5838659603)) (node (lf 12819325103) (lf 990896381692985366) (lf 12819325103) (lf 12819325103)) (lf 1044961022799544484) (lf 1144016568389681159)) (node (node (lf 4228079639) (lf 124809065988156) (lf 4228079639) (lf 4228079639)) (node (lf 15638077641) (lf 1044956070567280672) (lf 15638077641) (lf 15638077641)) (lf 8523735087) (lf 102266258800686))) (node (node (node (lf 172037) (lf 139651667968076) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 8191327223218675843084) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 8191327255104513048646) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 7527046280383705464964) (lf 1022407284896333838) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 8191102047635353419796) (lf 12148170899) (lf 12148170899)) (lf 6510338139) (lf 3457383)) (node (node (lf 5972959257) (lf 1022424878290599968) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 7010483408616565243930) (lf 4765294659) (lf 4765294659)) (lf 62129454243881) (lf 126459139121254)) (node (node (lf 1335331) (lf 1022439174357893188) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531386436) (lf 7969930278730879074340) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16175194289) (lf 125356809289786))) (node (node (node (lf 57349) (lf 1026943874973302874) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 8559964868217642598414) (lf 130304007577741) (lf 130304007577741)) (lf 119311441649815) (lf 3260709)) (node (node (lf 3288604689) (lf 1022418280415428628) (lf 3288604689) (lf 3288604689)) (node (lf 1396149973036613654) (lf 6789122477532624715798) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1843297) (lf 3383707)) (node (node (lf 12550627467) (lf 1022439172210409508) (lf 12550627467) (lf 12550627467)) (node (lf 56630687883331) (lf 8191327230915257237530) (lf 56630687883331) (lf 56630687883331)) (lf 1941731) (lf 6862972516317008347180)) (node (node (lf 6641602578041397330052) (lf 1044959922616074328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854109071898132676) (lf 990906278371524646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056371) (lf 15436513382))) (node (node (node (lf 1187973) (lf 15436906598) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 990879888481452046) (lf 97318524477583) (lf 97318524477583)) (lf 123159866687640) (lf 3277113)) (node (node (lf 10403094675) (lf 1130517865746268182) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 6789194535126662774806) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123709890896033) (lf 138550143148078)) (node (node (lf 87971266199692) (lf 124809335144496) (lf 87971266199692) (lf 87971266199692)) (node (lf 5973286983) (lf 972865486348320800) (lf 5973286983) (lf 5973286983)) (lf 7584194605) (lf 8265123224305089069100)) (node (node (lf 1035920284480454790) (lf 5903651734897633214476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14966939791) (lf 999920075367235632) (lf 14966939791) (lf 14966939791)) (lf 210015244632126) (lf 14630469686)))) (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 8191147079233580695564) (lf 15637749925) (lf 15637749925)) (node (lf 15101206729) (lf 8560181067388035842110) (lf 15101206729) (lf 15101206729)) (lf 3383707)) (node (node (lf 11476885643) (lf 1022424876948422668) (lf 11476885643) (lf 11476885643)) (node (lf 11879702701) (lf 990910674807488526) (lf 11879702701) (lf 11879702701)) (lf 9224371956382669815962) (lf 3473751)) (node (node (lf 963853893275631750) (lf 1130522264061280282) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044462) (lf 7674737329858134196246) (lf 139650796044462) (lf 139650796044462)) (lf 1612349146718330950) (lf 1080976068271767559)) (node (node (lf 6375858203) (lf 127558583386172) (lf 6375858203) (lf 6375858203)) (node (lf 6107537483) (lf 7010555471708161441828) (lf 6107537483) (lf 6107537483)) (lf 17114718439) (lf 117659421818926))) (node (node (node (lf 1220741) (lf 1135026967226826838) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 5903633721598635327502) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 8191327260602071187536) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 9961448974183116652550) (lf 124804099702798) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 990910675210141716) (lf 101716973740197) (lf 101716973740197)) (lf 69825364451415) (lf 3285391)) (node (node (lf 12416393367) (lf 124809335013408) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 8191075029336124031002) (lf 14161600707) (lf 14161600707)) (lf 132506789388489) (lf 16913301639)) (node (node (lf 12013838499) (lf 1044959921408114758) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 1044956070835716132) (lf 114912724082829) (lf 114912724082829)) (lf 132507057660081) (lf 13691682892))) (node (node (node (lf 598023) (lf 1144039664308437082) (lf 598023) (lf 598023)) (node (lf 1062946280693907596) (lf 7674539167076483022862) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9076798002144061571270) (lf 3309863)) (node (node (lf 10805715087) (lf 1022431474555158548) (lf 10805715087) (lf 10805715087)) (node (lf 12416622761) (lf 7305631311597431685142) (lf 12416622761) (lf 12416622761)) (lf 53332287299617) (lf 3506559)) (node (node (lf 120409073868939) (lf 124805710315558) (lf 120409073868939) (lf 120409073868939)) (node (lf 13490512067) (lf 7010510433512864399392) (lf 13490512067) (lf 13490512067)) (lf 1958115) (lf 963869287847215148)) (node (node (lf 8412526040113757855876) (lf 5903597691702104670220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8707854107422429315212) (lf 8560118009296671146032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1126035161941164210) (lf 139654889635966))) (node (node (node (lf 1646737) (lf 17047519358) (lf 1646737) (lf 1646737)) (node (lf 96218744414351) (lf 7010510423617259749390) (lf 96218744414351) (lf 96218744414351)) (lf 1794139) (lf 3522875)) (node (node (lf 14161207443) (lf 1130525562327777302) (lf 14161207443) (lf 14161207443)) (node (lf 21206900780) (lf 8191147084731138834454) (lf 21206900780) (lf 21206900780)) (lf 15101206689) (lf 123157382692871)) (node (node (lf 120957017686156) (lf 124806918275128) (lf 120957017686156) (lf 120957017686156)) (node (lf 7047028805) (lf 7674701306558673305632) (lf 7047028805) (lf 7047028805)) (lf 16980484325) (lf 9371954890327439704108)) (node (node (lf 2751782949) (lf 7010483400919983849484) (lf 2751782949) (lf 2751782949)) (node (lf 1071978771065159878) (lf 990910677626060856) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 17114783967) (lf 16107044918)))) (node (node (node (node (lf 1204363) (lf 117661435084876) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7674701295563557027852) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 990910678028714046) (lf 16174948497) (lf 16174948497)) (lf 3260681)) (node (node (lf 9887652990688889487364) (lf 124809334849548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686313) (lf 5903633724897170210836) (lf 11879686313) (lf 11879686313)) (lf 16980353243) (lf 3473755)) (node (node (lf 1677910037) (lf 1044959918455324698) (lf 1677910037) (lf 1677910037)) (node (lf 12819243169) (lf 990906277297782806) (lf 12819243169) (lf 12819243169)) (lf 128108608413863) (lf 138552827502678)) (node (node (lf 6375858191) (lf 1022435875420307518) (lf 6375858191) (lf 6375858191)) (node (lf 13758980235) (lf 990893084097576996) (lf 13758980235) (lf 13758980235)) (lf 17114718383) (lf 1144039661355647022))) (node (node (node (lf 122887) (lf 9371954913417183887446) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 675618013457858574) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232641372183) (lf 999920078051590232) (lf 52232641372183) (lf 52232641372183)) (lf 3326231)) (node (node (lf 1187857) (lf 1022435872199081998) (lf 1187857) (lf 1187857)) (node (lf 101167217918100) (lf 6789095455934860443670) (lf 101167217918100) (lf 101167217918100)) (lf 123710025195735) (lf 3482023)) (node (node (lf 12416458905) (lf 1044959918857977888) (lf 12416458905) (lf 12416458905)) (node (lf 125907840344261) (lf 8191183115727181119514) (lf 125907840344261) (lf 125907840344261)) (lf 1049465172316979368) (lf 1144046255204073479)) (node (node (lf 8338730055520019054755) (lf 138003474939984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 990888686185218086) (lf 121510062301381) (lf 121510062301381)) (lf 16174948529) (lf 1144031965176905814))) (node (node (node (lf 335897) (lf 139652607492186) (lf 335897) (lf 335897)) (node (lf 34637904994347) (lf 8559982882616152113166) (lf 34637904994347) (lf 34637904994347)) (lf 9076798002144061472918) (lf 3211569)) (node (node (lf 14026940557) (lf 1044959918052671508) (lf 14026940557) (lf 14026940557)) (node (lf 34638710399003) (lf 8191075027137100775446) (lf 34638710399003) (lf 34638710399003)) (lf 123710025212065) (lf 125355868651527)) (node (node (lf 14832378011) (lf 1022435873809694758) (lf 14832378011) (lf 14832378011)) (node (lf 14430036163) (lf 7674638256163890004000) (lf 14430036163) (lf 14430036163)) (lf 1859787) (lf 138550008266796)) (node (node (lf 56628540203047) (lf 8190993956846249820172) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027415695) (lf 990896383437815856) (lf 14027415695) (lf 14027415695)) (lf 139654554501334) (lf 1144016568389681206))) (node (node (node (lf 7379454317793767374980) (lf 17047715966) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 8191147080333092323342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 190221619118106) (lf 3162431)) (node (node (lf 1220629) (lf 1022407285701640218) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 7969822184643240591382) (lf 69823216705591) (lf 69823216705591)) (lf 1859779) (lf 102258474139655)) (node (node (lf 6375612443) (lf 1130517868027969592) (lf 6375612443) (lf 6375612443)) (node (lf 13490512069) (lf 8560145022098342395936) (lf 13490512069) (lf 13490512069)) (lf 16980484269) (lf 98967723884590)) (node (node (lf 3288670245) (lf 7010501415318493364236) (lf 3288670245) (lf 3288670245)) (node (lf 1071978771065127054) (lf 936853181466918972) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9408965512754617893054) (lf 139654889193526))))) (node (node (node (node (node (lf 286727) (lf 9371909862027747311674) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 7010510422517748121612) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192777) (lf 999913472794427452) (lf 62128917192777) (lf 62128917192777)) (lf 2072801)) (node (node (lf 9597722763) (lf 1022405085738827788) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 7305766415188206534670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 121510733373595) (lf 3293511)) (node (node (lf 1237015) (lf 1022421579353014298) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 999881586957058070) (lf 8523341879) (lf 8523341879)) (lf 130307497435301) (lf 918836587625283642)) (node (node (lf 6375612431) (lf 124807320944700) (lf 6375612431) (lf 6375612431)) (node (lf 14564270277) (lf 990910676015448096) (lf 14564270277) (lf 14564270277)) (lf 7584210991) (lf 11677384750))) (node (node (node (lf 1597603) (lf 1144039663368912972) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 990900779068473356) (lf 11611234467) (lf 11611234467)) (node (lf 14430134467) (lf 7969930297422576746566) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 11611021453) (lf 1022399588314824718) (lf 11611021453) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 7969714097152671875092) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1826911) (lf 3490145)) (node (node (lf 3825410069) (lf 124805307662368) (lf 3825410069) (lf 3825410069)) (node (lf 1515681) (lf 8560289131788860375062) (lf 1515681) (lf 1515681)) (lf 8781695141208057757862) (lf 15033491552)) (node (node (lf 1319065) (lf 1022431477776384068) (lf 1319065) (lf 1319065)) (node (lf 14698504331) (lf 7674701308757696561188) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992432) (lf 15302295606))) (node (node (node (lf 1237127) (lf 16913186902) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 7969669057857863204878) (lf 97318390292645) (lf 97318390292645)) (lf 122610110881991) (lf 3178789)) (node (node (lf 2214731789) (lf 1022405086275698708) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930775) (lf 8191048005539336503318) (lf 34638441930775) (lf 34638441930775)) (lf 17114587355) (lf 3219847)) (node (node (lf 6107389979) (lf 1022424878559035428) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878649892996) (lf 8191210137324945391642) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 614443) (lf 17046757502)) (node (node (lf 99517413531813) (lf 138003475005528) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793800333) (lf 990896382766727206) (lf 121509793800333) (lf 121509793800333)) (lf 2023603) (lf 138553498959968))) (node (node (node (lf 1253511) (lf 131956428636256) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 7231844330904412749838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 123709622509721) (lf 3408183)) (node (node (lf 1543675923) (lf 1022424877619511318) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078634) (lf 7305658333195195957270) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 123709890961617) (lf 95661135872007)) (node (node (lf 14832378005) (lf 1022424879364341808) (lf 14832378005) (lf 14832378005)) (node (lf 1646665) (lf 8191183119025716002848) (lf 1646665) (lf 1646665)) (lf 9224444023323630321834) (lf 8265105209906579554348)) (node (node (lf 127005338427555) (lf 6789077436038792790028) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730767) (lf 8191291214212866113584) (lf 16040730767) (lf 16040730767)) (lf 139105000063196) (lf 1035945568885194806)))) (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 7674638245168773726220) (lf 15637749927) (lf 15637749927)) (node (lf 101553901350691461164236816) (lf 127558113624124) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3416479)) (node (node (lf 10403045515) (lf 1022418279878557708) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 8191210130727875624974) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9224371956933029675162) (lf 3260753)) (node (node (lf 5838921751) (lf 1022431474957811738) (lf 5838921751) (lf 5838921751)) (node (lf 17114325179) (lf 8191210135125922136086) (lf 17114325179) (lf 17114325179)) (lf 1062975421309026468) (lf 963882479503720524)) (node (node (lf 6375563287) (lf 138003205521468) (lf 6375563287) (lf 6375563287)) (node (lf 15638143177) (lf 8560289137286418513952) (lf 15638143177) (lf 15638143177)) (lf 16175194343) (lf 1135009372356165678))) (node (node (node (lf 303109) (lf 8265123247394833252438) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 999920072951316492) (lf 12550791339) (lf 12550791339)) (node (lf 981902380672499858) (lf 8560262136579375169606) (lf 981902380672499858) (lf 981902380672499858)) (lf 3178773)) (node (node (lf 1171471) (lf 1022408384407977998) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 990896381558767636) (lf 12550824099) (lf 12550824099)) (lf 69825498701911) (lf 3342697)) (node (node (lf 5973155865) (lf 1022425977802244128) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 7674566195271317061658) (lf 13356277955) (lf 13356277955)) (lf 1621357445551554600) (lf 131956697071623)) (node (node (lf 2617548835) (lf 1044959921273897028) (lf 2617548835) (lf 2617548835)) (node (lf 12248998395249496195084) (lf 990906278237306916) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16175177961) (lf 12483723322))) (node (node (node (lf 139271) (lf 123159932829786) (lf 139271) (lf 139271)) (node (lf 792728653582860428) (lf 5903651735997144842254) (lf 792728653582860428) (lf 792728653582860428)) (lf 122609976533143) (lf 3309861)) (node (node (lf 5436088337) (lf 124804502355988) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 720658407778156566) (lf 1515577) (lf 1515577)) (lf 53332690018385) (lf 3408255)) (node (node (lf 14698111115) (lf 1044959919126413348) (lf 14698111115) (lf 14698111115)) (node (lf 12027664485213765386246) (lf 999920073890840602) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2056429) (lf 1135002775152082988)) (node (node (lf 8412490009117514285188) (lf 124809469722718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8117504253868195217548) (lf 8191291208715307974694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795) (lf 138553901613158))) (node (node (node (lf 1253509) (lf 1144040764491153510) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 8191075022739054264334) (lf 105015240155279) (lf 105015240155279)) (lf 119311374549144) (lf 3309881)) (node (node (lf 14161191059) (lf 1022435872735952918) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 7010555464011580047382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101272273) (lf 1144009971319816199)) (node (node (lf 120957017735316) (lf 1022439173015715888) (lf 120957017735316) (lf 120957017735316)) (node (lf 7047028807) (lf 120957016965152) (lf 7047028807) (lf 7047028807)) (lf 16175177957) (lf 119858310889516)) (node (node (lf 1035923583082487942) (lf 8191048000041778364428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966907023) (lf 990896383974686776) (lf 14966907023) (lf 14966907023)) (lf 210015244501054) (lf 15033172022)))) (node (node (node (node (lf 1138823) (lf 9372026955618059157562) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 855760899175579660) (lf 12416589993) (lf 12416589993)) (node (lf 16174948553) (lf 7969930293024530235454) (lf 16174948553) (lf 16174948553)) (lf 3178761)) (node (node (lf 13624369291) (lf 1022425976460066828) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 8191327224318187470862) (lf 11879702697) (lf 11879702697)) (lf 15101305051) (lf 3227993)) (node (node (lf 117657945956486) (lf 124809334964250) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819308721) (lf 7969885235038023893014) (lf 12819308721) (lf 12819308721)) (lf 1612349146718330918) (lf 13691314252)) (node (node (lf 4228046863) (lf 1022424880303865918) (lf 4228046863) (lf 4228046863)) (node (lf 1679563) (lf 7969786163542802956324) (lf 1679563) (lf 1679563)) (lf 1958119) (lf 119858445107246))) (node (node (node (lf 1351813) (lf 9371927891819419615318) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 6124994650483552600078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232775721031) (lf 8560262142076933308496) (lf 52232775721031) (lf 52232775721031)) (lf 3293461)) (node (node (lf 11745239183) (lf 1022424877082640398) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 999920073488187412) (lf 99517816152213) (lf 99517816152213)) (lf 6376087639) (lf 3375473)) (node (node (lf 14563877015) (lf 138003474546720) (lf 14563877015) (lf 14563877015)) (node (lf 8338874188302428700867) (lf 7010555466210603302938) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1080992019110461640) (lf 15435874309)) (node (node (lf 11476983971) (lf 1022435876628267088) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 8560289139485441769508) (lf 121509793849541) (lf 121509793849541)) (lf 16175145169) (lf 981902378591273046))) (node (node (node (lf 204817) (lf 126458467762266) (lf 204817) (lf 204817)) (node (lf 1062944631225090188) (lf 7969687072256372719630) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8191327264458147414166) (lf 3457325)) (node (node (lf 11879456911) (lf 1130517865612050452) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 7674566193072293806102) (lf 12416622745) (lf 12416622745)) (lf 1585320401457315920) (lf 16912539653)) (node (node (lf 981886983751221386) (lf 1022424878693253158) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 118210990497987) (lf 8191102054232423186464) (lf 118210990497987) (lf 118210990497987)) (lf 2056431) (lf 981883686356729900)) (node (node (lf 1368103) (lf 6124958620587021942796) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 855780690384879664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783975) (lf 1008908577555300406))) (node (node (node (lf 1384601) (lf 16913317990) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 7010555459613533536270) (lf 105015105904783) (lf 105015105904783)) (lf 190221820584010) (lf 3244349)) (node (node (lf 12013756563) (lf 1044959918186889238) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 828744798835245078) (lf 1564735) (lf 1564735)) (lf 8302034753247350751392) (lf 16912908295)) (node (node (lf 2214813719) (lf 1022421581366280248) (lf 2214813719) (lf 2214813719)) (node (lf 5973352521) (lf 7969849211738563002400) (lf 5973352521) (lf 5973352521)) (lf 15906676941) (lf 15302230060)) (node (node (lf 3288670247) (lf 7674566187574735667212) (lf 3288670247) (lf 3288670247)) (node (lf 999913480043151502) (lf 8191327247407931654200) (lf 999913480043151502) (lf 999913480043151502)) (lf 17114783935) (lf 1144046255204073526)))) (node (node (node (node (lf 1335435) (lf 1026940575498846284) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 7969849200743446724620) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579145) (lf 8191327250706466537534) (lf 132505178579145) (lf 132505178579145)) (lf 3293449)) (node (node (lf 9887797105876965343236) (lf 1022439170599796748) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879686289) (lf 6789077440436839301140) (lf 11879686289) (lf 11879686289)) (lf 15101305037) (lf 3490139)) (node (node (lf 2214797335) (lf 1022407286104293408) (lf 2214797335) (lf 2214797335)) (node (lf 1564849) (lf 8191291199919214952470) (lf 1564849) (lf 1564849)) (lf 131407143297191) (lf 1008926172358901850)) (node (node (lf 10551960982613844508686) (lf 1130522266477199422) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1663171) (lf 8560118002699601379364) (lf 1663171) (lf 1663171)) (lf 1958063) (lf 8855473078959908634670))) (node (node (node (lf 188423) (lf 1035953272982913110) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 7010438366023221690382) (lf 26941055082509) (lf 26941055082509)) (node (lf 1540282755513507910) (lf 1044956074325377112) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3490079)) (node (node (lf 1140973581) (lf 124809334865934) (lf 1140973581) (lf 1140973581)) (node (lf 828761849185206420) (lf 7010456384819777716246) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101321435) (lf 3539313)) (node (node (lf 14563942553) (lf 1022408385884373028) (lf 14563942553) (lf 14563942553)) (node (lf 918844288368394372) (lf 855768595756974106) (lf 918844288368394372) (lf 918844288368394372)) (lf 1080992019110232232) (lf 2064389)) (node (node (lf 1351717) (lf 1022439175163199568) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 8560081975002093977638) (lf 114912724033677) (lf 114912724033677)) (lf 8892402629997261095088) (lf 1008926175378800730))) (node (node (node (lf 598041) (lf 1144052858447970394) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 6493974567954688507918) (lf 34637904994343) (lf 34637904994343)) (lf 9076798001593970114710) (lf 3244337)) (node (node (lf 14027071633) (lf 1022401787874983958) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371881812010) (lf 8560009908611962896406) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123710025179345) (lf 1080958476085460999)) (node (node (lf 10403094669) (lf 1130525563401519142) (lf 10403094669) (lf 10403094669)) (node (lf 15503777987) (lf 7969786161343779700768) (lf 15503777987) (lf 15503777987)) (lf 1859755) (lf 1144008871808253996)) (node (node (lf 88858040197222780681601030) (lf 7231790286609372577804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966988999) (lf 8191210149419573297200) (lf 14966988999) (lf 14966988999)) (lf 2072827) (lf 125358016397366))) (node (node (node (lf 1138699) (lf 1022395190134030348) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 7010591488410552565774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1558297154224209946) (lf 3350935)) (node (node (lf 1243006692703223812) (lf 1022408385213284378) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823216705583) (lf 990893083158052886) (lf 69823216705583) (lf 69823216705583)) (lf 1859747) (lf 126452897726518)) (node (node (lf 2214780943) (lf 1022435875017654328) (lf 2214780943) (lf 2214780943)) (node (lf 14027399367) (lf 990899680899006496) (lf 14027399367) (lf 14027399367)) (lf 15906480301) (lf 837765192095285294)) (node (node (lf 3825541157) (lf 7305649320498383061004) (lf 3825541157) (lf 3825541157)) (node (lf 1071978770662473870) (lf 120959030247484) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2089213) (lf 1026932877709377594))))))
set_option maxRecDepth 524288 in
private def p19932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a408944bd897a02c6212848c802302c400843f78ab20fda35ec32f06c9004600886168d7700ac68646b58bc633ca359c5e518dd024e02280928d6313e468c468185f61a0229cc5e30a710fa602583e88d5f0bf463446a98b0e329207fc02d01fd070601781c0813b00ac04e409f8056027a050c02b0141044601f8110816b00f405a41e1808207820f1c04103c5077e02081de86a3010c1a8434f80860d3a1a9c04306a5193635a864c8c4f1ad431346618d6a1982347c6b50d1d194e36086528c671b04319463f8d5218fa351c6bd0d611a4635e86ba8cff19fc35746898cfe1a4233ec67f0d1119ee351867a8cc71a8c33146558d461952327c6a30c9d004636280108ca31b1433e46218d8a19422a4c6b30a91018e31080628c3f187c03146198c32018a30bc61700c5345627e8d169a0f011c6834cd788263452660c57f198132a60248ca8996f13e465b4c9f806a327a30ac0470c29326e2f28c9a992708246494273812a09ca638c21b18e107a602481e883d701240f541ed809207b20f8c04903e10d9602583648bfb17842fe41ef809207ba0e7c037039d12462f18490891f178c24742ef8bca0bba24ac5e3092912362f1848c8927178c24944998932317a0dec4ff03790cde27e83368a5313ec2944115808e045208cc0470231045e02381168177011405d40ad806602b2082c0350209044e02381128a1713e4285450d89f21432293c4fb0a4d149627d85248a4713ec29141cd806e07320eac03703a9074601b81d083a700dc0e9434180720d0219fc039067d0d1601c8344868700e41a1434780720d1a174c5e505d10bae2f282ea85db1794176450f89f2143a2f3c5df0bcd31262f18cd68c1b012462440118c1a0042049c0bb0122024c2b34d2786ca13f419a85d49a4b157c11a82330baa348e2138429005134862af855d013232b268fc17502de02240564d1d808a01241404d1b8096115a68cc4ff0abe07441294d1787020e1c19b4d158b220e5c1fd4d1396662b6c0c58a6c8a2f162c0ee85168caf1af432b4d1185661752687c1f512c1342e68580629a1b018c68580a08a2b162428a461b8d82186c0314cfd881a31f667e80628d8f04d403e46398d8a18e2318c6c70c61188e3118c7d0525342e68186189a13190c0d24d07826e044a34bc6c10d2d18b6362862c9a0b16241fd83f9094e0d242f986ab0a29340e36386229a03037c03e4cff895620c267ec61b0d821a32325c6c10c9533ee06c807c99f3050403e4cf7854a0a8c03e4cf58b260a0a679ccd70926159c216842b0456089c01446c385620abc6574681828e317423c86758cea1a0435046938d861a4a678c0e100f933be340867499db0a5413f4ceb852a0a0a356c6bd0d590b7e17e82de999b33343e84ce98bfe1f42673c39519c53396254847699c7051c670c4ad08f5337e2ff87d299bb32b42b34cdb82a231323d4c3070f5133662c485ea99af15742e7849299ab0e842b342cd821e0b32669c59f0acd334620983f8999f0e5c1e64ccd8aea1f2a623c5e5188a0bb462382af056232ca30ec61d00c531162f28565046608d4622466b8d8219aa337c6a30cdd332e2c285ea8d631ac42a44cb18bca174c15782b119621252664c5e5091e174c1774cc78bca08bc18682ea998b0e5423b4cc38c0e1f4265fccbf0d250b9e2f2822f0626167417385c70bf91b362bf86cc998308a4366c0ab04a91a66366869898cb17940aa83a718ca1ade2f2823502aa0bb2353c5850be1184630886a68cdb018c33682d28c2b03c408c446d88c61102234c46900f211b222ec6990c2a1adc2d4445788ba171422b4cbf8d861b4265ec3a3073e00a265dc5890bd932e627d859706c6176c2944cb7841e08242854c4989f613fc0f5469f8d3e31246364cb58c221a7a364c5e50bcd1a6e364869a99670e9c658c3a5005132be1ce83990051183e2f5860f0d351aae35586d0995b13f427f80288d171af434546cb8d961ada644c57f191132ae2c285ec995306e40f84ca7845e0a0a32dc4f90af23222309c6130cb51aae36186aa994b087c14582649947088c1704ca18aaa152c28546598d7a196264fc0eb020919b6336861d8d6a187264ec037041206c40e84c9b85520b9a64cc5c70ba6115264bc4450892175264ac035027201f2649c1b1039d32460248225044e07aa647c20b04120942139c27305c632360db823687d30fa4645836507be0cbc1e64c8b86fa0dfc1e64c898bca08a42b34c87872e159a63cc04918f13216024820d00f9320e10182d09903122c2b34c7f8736159a63ec6c70cb931ee03a807300ca31e60f6802706c931de2db842298eb012c1c1807c98e705641604c71871a16dc29f46498d8e1922341c209009206c40f64001801a000c0008063069e185c362868298df08a412b816305d931b618385f2887f118c21f4c6b8b3e0ffa634c2e118a7314c2f64c6798b6135a307c60f0d9d31962e984948a7314e424a4c4d8bca3132631c57d04a9318615482c08a1313e42844c5f8bbe15ec2f34c5d828e0b8262dc6cb0d49316619d802898af178c21284c30742123262ac5e3084a130c1d0849498a71b3c338c6c90ce131462f282e6989f0e2429f4c4d84520baa365c6cd0d95312e34f85ef1893184436a4c478926174c1764c45892614e6215842d005114de29b807b0a71) (ReplayFast.packedGroup 6 0x343e7278d0f129d25ce2dc8536823713e42be85e7094613f41a284a10abe398427d823904aa09440b180a302d6323c08d88cf8c0a14da462c12d024a236208dce67119e25cc08d8e471af6237208dc11b025a047c09288d9118a11cc2348e210716112c7224e479c8e35ec46988c911960dd402080cd0c3619dc17a4d7b9cd235ec07480e711bd39a60238cad01ca35ea647c55f09f613fc64781ec919f391c27d84ff132a25944ba8905119e262410280cd04260494074837501fe18d430e804103da2552733c5d109f213fc16782bd03a201ec03b81f308e6399c467898908622632733c12b05ea19dc33582d29ccb034c731c0870175398601b803304ad397e0928d7b9af60bd272ec9950ba213e427f82bb05ea36a433c88a30c4e396e0638e59810602726dac4f909fe36d272bc13b08e5210627c88409cab13e43e54e5389d6376a728c98b09aa2632727c20103f624fa726c37906ea269a725c0c7019e22626e2c6311b8939261e383449c8f00b401888d29c8b15542ae83f49c530ae47144e43938613544e64e41808200f4457428f8b460a3a4b9ce4112e607dc4b04e41840a07ec4a84e2f870238ba71fce3f126624e426789309c7f38fc4db84d1137d38fe26a84d3139138f646c84d511a938ee0a0838108e538e64688431132d38a627c84ff1c5138de06686c49c6b170c2e7845b07be1162719c4f909fe08540e84e31925a10c449946b189f213f41a1406d80da01cc06e80e10d6138be27d84fd088e0d92147c261051d38b61de8385068138ae1c280dd077e108a391c4f90e45376e06e8dda9a5b34b41464e2984260742713c14f029600a2712c54b0aa60a0a711cc9d1c2615e42844e21826e11341c0846e9c3f0cbc1a14e1d87420fea70dc6411c3318c407f4e179bd6046270ac20d03d9327e0988c9e9c2706c40e64d3f855e08cc6284bdb8a5234fc2914ba58a1e0854284415582aa361250dca1b174a08fc5ed4e118b7a0caa707c0d51a7132c62e98cb09c1b159411982350a71382e1cd848c9c13176c6c74a63832e298a703c5d30902122462282ee9c0b04d408b4e0380e2044a658c495074e32c2700c3630bb61152623c489188d342630d8d089bff15e412a4dfd81920a3404e8d030cb937ee10a81d49bf316142b584050b4937de0d881e89beb171c15d4df3855a040415e4df184b209540e1822b005137be36585ea9bdb10946a94d8f8bca363a6f5c0f501e617526eac3970b3e37526f4c22d03ce166413f4de78046358a1ebc6210c2d0f3e1eb8551079d3796157823305d9378e07f82d10cde18da0f0c51303c1321e1a1833f0aee321a310c62103be096c05d4b1b8056032c30b46ef8aa615941e943fd857204121fbc3f707f91ba6021803f1635198e2ca85fc851f187c331828e8dcf1bbc37482fd0dcd378603b84709bbf03842114ddd80e211c26edc3c10845356e24d8d5a9bb3152c2ac83d29baf118c3b44dd58afe364a6e9c36f0c3537462a8856504a1373e16a832a9b9b04c407581129b9704a4073843b022137261cb83d29b8f13bc211464f81a6300a07bc0f70ba9017e02f805b00c2070432786370c52371607f80090139370e27784729b83192c312809c9b7f0cbc19f4dbd81ea04626ddc1e30c42191a6dcc64f0c6d36de16481af03c502d604080b49b6b08440e84da5997a369267ec213039d302e1bb84d5019e33f2601c08701592db66058c0309a62db26d9c4af096a21326d8c0c301822d726d7c0cf018a297a555c02d006200bc5554dad86ee270a65dcb6117cb2fa426a8be48a2b32ec35585148d7b0df435e4dab835e07026d4c249039d33fe4218cff107117c62f88c5b98b6136a6d3c133022d36962cb85669b47062c5324da1866a10ba692cd2518a1367e07881149b2f32d436a8d969b3b165c2ed83630a45366e1c785409b330c1c2f74d97860217ba6cac5ff10f1364e11285669b23167418985fc9b1f0aa46928c9a9b1b32f42b34d8b9a4a0bb26a5c5971a95362604380289ac316746b0479f8b1a1e7a6c0c30d1b011a7e15482ec8a8b051c34084790a8a1a7a6c3c2a905d1361611a82ea9b0714ac2924d81845e326a6bfc225052a09526bec17702f62c2a6bdc6770c6603fa6bcc1190c2a03cc1744d7780f601dc239446d821e11b2205c379081535d62b282549ae704dc08b478b86060bec3c54d71841a07ba66ec15502a60b8c66e4d6f8b3617f26b6c071084535ae15482bc9ad30e842464d67863e17f26b2cb2302fe2a5a6b1c1330225358618885fc98cb319465882e89abf01c42394d5d861e35326adc39b015535662be85e69aaf118c2f78c5b09b135561148c509aa70e6c24d849298fb0aa42ea440b98fa102a6a8c6d50bdd353e2bd84a30bcd35361148c9a9a970d8c1fa4d4986660cfa65fc30d1a2d02ae2bf80ab07a5110665f84409a8f32d423c4d458b32148a6a1c151188d35062ca85d70a52148c10785409a7f083c0f44d3d81260fe269dc5750a1134e604780ba9a6f03c469ac135022534ce11482ec9a63086c29f4d2f85060a1411681ec9a5b198c30f4d2b8c3e198c1484d2983960aea68cc6cf0d36331268bc22f18a13436208839707e90a6614c829700f933961ca8ce499e70e8424b848c994b086429d4c6f853e0a7403e4c6981e2044a362c61f0cc60a4a360c45708aa)) (q (ReplayFast.packedGroup 6 0x63c5654ad38386095a15cc15f0572093a533ca6703322b4a541cad9033229aa530ca6d15b606645c54a3b94762d9c566819914c128ee5418b01030e28ea595cb2b16ce063c5664ec9830e28e2706cbed03062bca658c22f05d50f267068cb105d90ee61dc83c90acd3b1e34885a888fb0e5423e4ec59a6a044c08182bc9d870cc41a24ec182ea036c68f4c598aee142462c850a9d7f07140144ebd9d663adc19f4ebb827604121b0c04b06c200a20f5c20d03d53ae62cf827e9a7b156c2af85651a793aae755848c999333242b28490994314fc2854ba5974a14fc284451b991e146c6504eb79d6601ec1c481cd0a153ad6010842e989f142c627850e98b3071462c4eb38a1e2e940e641319c0a045c09882bc9967174c1568cb309293ac624b848f9d5e389c2478491085a0e9c0144eaf88560e942464ea1804e0cd47504ead838606f2755c5cf0acd3aa61548d329d4f3a9c2e9848c9d4f1244246842b0576070c7134e8f844a15cc2b34da589f636926c5c5e51b1534962f28d2499bb179466e41e383f6078a6f1c1271bc5302e0968c0a9aaf12bc6ab4d278096349a623c37b1d1d12062408c468a8b12e42a24ea18b2a3a82680c0471a01377610b8ddc8c3f049c30f435186ea0d4228dc20f0a3507860fd81e09d4b07fc0e04ea3896636621e1c0d307850ad610982b49ba704c46e94d0789be341a6fbc21b1cd125de2ec89769b5707d46d5406d8a9a01b217ac54d05e90ff609c83fc816b02fc05a4da9842236a26d8c0c51b6136be0688dae930f034c4c34209841237da70fc37d1c3d324e1c386b08cc7175c3314c53806e324a16fc2fd18a60b7a750c5d717b52a0e0bf818315053a261568e888d8732bc361814905d93a7e24e8e809d3b0e3c2394cf9842e33e274dc5990a4d3a661a0802101593a5e10881cc9d2b0e342dd82190a8139b619f8e6d06853a4e28481ce9d23167c1fc4e8f840e3a36097861a9d17035c69c4d419a8214da04bc6610c89025604b80950acd3a2615580288a7316441cb85710acd054e29c8153005134060998d0098fb179463e4e87829a05246564e8581ae024a6eec213049d0a1603a8ddc84fb0a142ad827c9d07161c1334e818aea179a73fcc9b0aa6179a73ec59d062208bc19482829cf70c846b74cf5853633d273cc22b01311abe11186ae9cef0fdc35e8e5f072e165c1fd4e75867e397c19883f49ce7340c7264e71877e0cfa07cc08d06c903de07c80f69cdf020405f809e9cdb15dc2854e6b870201f2727c3a9013d13a60418e4e84b313a409f8472849f093c2a982588a37146c0f585930a7d386e26a8e1b034939a60a082d89ccf0e241a14e6387060d92730c16b04a9397e197837d067d39761c3846a9c9f032c1d5809e9c9b020c04f4e318bb213246b74e138c8206926e9c0eb0229371e10a8c749b8b010c6e94015802a006403e40138026005c03e4c779a063712275c38d09d631da15ac2b503a1364610d853c811b165c292408b811602342b34d07871604dc225846a991f08247094c0380e601ec0568021067d0d46196851306a10f0e1e18c02932b0e2c6e349878b3e398a4bbc4c91b2109c61f583f10acd09ae13582710acd0ed606e83b5011a02b230fc0e901fd078e020836f0a26187c32a81e292eb03c46834955803e02ea482c21b0426142a468c89909aa226a420c99d09aa266233dc08f195919e648984d5121d0bd62af82f48c5313544bf4437818222ea17ac2571b6a0952179c5a312610b4646381291265046e2be85e70b86173c2af84f909fa08e425184a1068a046c16882f3125a0bd40b0816b11f2095444380830c4e027449880bf0b7a377c455838b06fe0f94499892f1272115421b884085eb046c17982d10afa179c25084a3118e0bd427c84fd068a24b42af823902c609544438627126216f46ef838b1c61189e1d580cb01410bd6179816d0236231c47c80e90afa249c2e8823905ea19dc33c8e550c66198416082bd01fe0924647831b00ba015c49189211252097c14642f38afa179c2af816906520952168c11b0afa179c2af82390c5219ec179862704aa0ca4168462782c605a447c42f38c4a18cc08d857d0bce189c0b4816b118e03a417989250cd3049c07f42f3924e18a433d823906360bcc16e89288c4f19a4314867b0236221c19386268cd318a433d857d0abe026c12a83250c4f15f42af825504ae36d42e8811b0bce08e415e816705a30bd4493411b89f215f42f384a309fa0d142af8e6109f613fc11c811b12e619a412b82111b6a23440b082b902020b444ca8905131222444ba803106ea031c72d812b040e189430d804100762554690826d03d50b462be855f0cd2095c08d8db50bce084446882b902c213ec27c897309fe08e44bb8295063e0bd40f586770cf219ac31389871cb6240c48382d111fd261e447889311160b460958207058a0b424bbce5d123923462e887a7864a0af2334c4fb09f215f408d89730bce17440b1816b049234cc3d385d1058213e427d84ff04720c9414a829d063e07ac687866912ea240c4bb87ad85ba1eb2334c125130e19a44a288d111f9261e4aa88ff11a303a472f46699b56192432586690cee0b4417a82c5130d1e9e2e882c109f613e427f8325052a0a7418f88cd03d6234446482c50f4d391e07d8cac9af739344d783711385) (q (ReplayFast.packedGroup 6 0x21660258e6a909f044c79d46ef872e0efc19783f881b7036c07086ee90770354411cf5506551e1e18383090f0d203e25684b310b91e666ca8799099a182c4078859093a208a414c1351b3d203e3cc8d9510f612ac43c883b094620a46628cb50daa203a41dc87910473a04438480f8d5217ba3f7c60707651e663cc83b28a53070c29447c5882a13da3ccc60710f10b3617d82cc8ee702ec69c8d848e4f05e454747258b360ffa354c3070fe9150e1cb8e38892b0dfc1b243b3876621a223ec5e30aba0e9c77344438bc63ba424a442d8bc6109426285d919663c4a1d9c3b3109e12747db433f885610b42a8833e87671aa465a8443101e0ecc23e88228767353c43443af8766150c1d746b389f613e429e46a990d217fc435872510ce1b547dd8caa8b1b089467644439f821acc3b98fbf198e1e643f78fbd0b1a110c43281dd1f8a1b4c32c86a910ce1c9630288688887110c4304215842a073a221cfbf0fde331c3cc858d0d661dcc7de87270e4a3f1436986d10cb21a4434987c50552362c176883b0ab612ec0878fc910ce15b414586a90b4e075c29584429f933efc15482ed0ab6154c39287271b1620ec66385310a160824221c5270692110a5edcde505d20bac2e382b10aa6156c11a8eb317b60cbc0144fc7855e08cc1774fc59f7e1fbc63684bb097220ec62a884e9f7f3efc0a8884e9f8708fc5714b69950a2da40bf8b049f7f3efc7e0c86b0bfe21a27dfc4b91f7a17bc367869b028a11e27dec7c51b021e6418187ee9f7717fc43583070fdd1ace35987c499db167467646b38d6615f443446b390d20aa46ac86b3039621827dcc0890051312e625847a9f6f3a044304fb590d63e6e23188489c130aa47878e088a530714294433f874e0e6c19f452998a614962948f9b0a49305e2698c169f6729ac0cb8ad88c9707f4146865f0c96186c00381c09b7706bc6dd8daa9f630f7c19b4faf9c3e3a427d6c1b3046d12f624b84bc9f5716441fa4f2d9e5a3a427d4c35d07e93e9e610818515313e960b183cc9f471e1c17e878c9f43118c4234f9f860220027cec4c71eb931fe2c98c7e9f370e0c10a85409f33010c02085189f2f0c3c77c4cf3897e33ca7cac5bf0aa20fd27c9c593053616fa7c8c44b08d13e3e06a80ba9f1b387c1fc4f8b860e1f627c4c59b07e93e1e1c083649f0b0a8478e4f8381e23e0604781569eff12bc6654f7d845a3352307c4ab0c1d3dee26583f49ef30e1c01c804501ae33e27bbc39708260f327bac35f0bb9396e082816c99a708bc6694d0b9a16396a351c3950d453b6e2bb8eda98ff178c63f458f8ade163a77ac5711de9364e2ef8d92856b06d415a43d780820f5a7b7c2d51edd3dce03984229ee301cc2a04f6f842a0b0a7b6c31b05753dae2638d689ed30d7c5ed4ebf8aea3afa6afc0751abd3d9e1888e309ecb0ce42958d3a9eb3176c7ac4341865e0d0223fc6710d3611fa7b1c59107f13d86202856b0b513b3e2c285a487ab0e5c1ea458f8b1e3b3a7afc5e90c1536362c88d8c9ebb0e8424a4cd58bc633527adc5e307423354249814b19591d5608787549e93241416c4d198bbe3d2223fc47f0a8e31722f9cd190be51d3e110874e9eb30d8c22f4f5787da159a7aac07300e20b627a9c55b17b53d4664a81749d7703b475d4f4f8b1e149a357c58d0d5d0e76052839d07a50cee2bb8caf067600a26ffc2291bfd3d360a88ede9e97125c62b433b86760f327a4c59f1b253d1e07981189e8b178c1d084c318aa335413b822d18d60d747134eed823218547764f43893a350a675c59d19d53d0616a81ce9e7f01c41534f3d86ba0cda79dc47308b53ce609b8e9c9e6f0c1c3eb4f2f884a130c7978c549e6b1a0c13f4f3384423172798c2b105d13cbe2ed83631c0225d422f4f2d9c3e0f32795c58d0972183a118c5930bc615c41184f298996307a793cc5702ba3152792c49b18ad3c8e2ad82549c17126c7054f2186760cda78fc14f074e125278ec57304a914662c485189943073475b8ca09e37082c1534f1981b234e278bc49d1ab10cfe75f833e9e2b0e141fa4f13884a131424a4f1182a23152787c037006a0b02786c49d18ad3c2e2638d6e9e130d8c2ed859717b53c1e5ad8aef02fe29da782c5c70bf9362e2ed8d8a8c1f183c6624f03828e12e46cb8478905f12ec4174f01996a331277fc1dd0a313bf62c884130b7d3a3e2c98e8e9df70e1c2394ef982a2361a767c5310b7d354e7678cd684630e6c24d8d53189210ac21682310acd3bde5468b0d02fe2de277ac4131de70e5c1e84ef1870a0d1a23ec14708f90d861b08bda9ddf0c4c68b4d938afa046c6c94ebf807200dc287433f9d7e0cfa776c42d1aa53bae1cd83d2996732cc774c55d0ba932ce1558cb29dbf125c76f4ee79d12175271cc59f07f5267671c899c9dcb0124025852887630e541d84ee382a23aa242bc76f10ae3b860ee86a89dbf0e8425f84909a2300940138d10846308c411680289dbb10c45c34edb804e0cec7594eab8b3e0e8425f848f045a3aaa66ac59f19a93b662cf83f49daf01e403b85409b07196434882650b4e075c6c14ead85563ab276ac0ed02093b4e5c78a7103322b7a756c2271d593b4611681e703793ad675a81569d9f02a405280ba867f143c2858389067d3b36012815698ff15c463f4ecb81b602b25b3cb631652) (ReplayFast.packedGroup 6 0x255c45b813d00f60e0c30689af04da259c2df85a30f3104f6016805f134e01b401b8979024e187401e88b70086269474383ef135226b4267804112ae00dc4bc812709f20b4c64e8947027a1bd40d281ab12590b4e07e85d109f61a0c15f406d86ce0ddc1b58fd51351017e01b866b00be242c036892d02fa05e421c406d8652259c036894705a6137c11e898889bf13e43ac42d38d0a01b602f890b01d200dc4bc812701fe18dc33780fd09f23f4c64e896712ae320c1628321132d017e02f84df1259017e02f80c70182225445b8033008a0f9433d89ad0306239a02fc03712f2017c27c84fb03e6081c10189af12ce16ec1c6853a80bf19744cb82d30c4a197c036831f006e03f42e882bf128e25e409389670d0a017c44a81631355017e016823f013a31dc36c800b00be1862342c55f0a9a0942036c03701fa13e427f8fd312ce1a140e98c9d047201b44ab828d04b6098469c88b68d0b00dc335c0fd1c710b4e01b89790cd6049c169413d8c8619ac09381ff05a500de01b813d125a0c6c4cb865d8312061421cc9ad07ca22da09ec4df02790d4e1218988852309bc69c413d86a624b41488d03121604f444a84390646259a21cc0c9087239621a9c90b024a1a1209ec90b06a619744b3813d0d0b03a470c8290827b04f401b80dd00660a443248129023a26a4473838b190a34044ab8213128e262411e8daa8cbb00dc01980e9052218c410b80ff025204744d488e7071634021a9c92d12160d4c0bc88b686a724b4485803707ca05f44d64037852219240168fc112ae010431d803712ce07dc32e892d024a1a1412d8261116e3994346865d1f82255c01b896703ee01041a9802d112a10e467d468d806e259c7e08957005a010414886490c7607dc32e892d024a269c1a9868504c222dc12d8fe10c361a3469c807500e2302c20689a9099a11ca342c9a71fc20d4c695465d806e259c14886491f82255c31d8d030cba22540b489aa8cbb10e472c890b09bf05744d5443989f213fc11c823f19fa251a01bc2910c923f044ab863b1a0600dc45b8439112a020404e82391f7619744a3443989fe13e46d489471f82255c14886490c6236ac11c84390112242c07480ff024a137a21cc55d0a9a3b2c1e6816302d2242c49680e91f9d00de14886491f82255c31d8631008a00dc21c892d024a1a140198087195a039407f46859f82255c14886490c7600dc3428946806f011410b82911a0613e427f8037039e36a411c889518ee396408e890b0cf6239a21cc2910c923f044ab894708721a1644a865d9312090c6d544398872371a31dc9a709f213fc06880c50196033c4b388b7112a24b46d48dc7128e10e611c8daa86a70d9c32e42919f8200b44ab80410522239c08e8fd919da18641a98dcb134d0d4e4ab829111ce04747ec802d008233b430c83530872225406480c70c750d4e342838b06fe0e344d489a5135e10ec28983529b970344067863b92ce137e191892c887300cc4ab829111ce04747ec802d008218ec676861901fa170c2e785d10b9213ec21c89a91c6a349c4d28dcb0596265c18b8967019a030c49688b7008a021c0ad8e468873255c14888e7023a3f6401680410c7633b430c81411f8a10d421c89ad09be11aa7e2c0e7023a04441658997062e3f744b34ced91ce0d9c32e8ced135e0dbc4d283df07c226b40cc88b699db086c676465d89f213ec32e42918522265c7e2831712cd3f1614889971f8a3f760668fdc9f8b255c0fb8291132e255c020802d09f213ec7ef861906ce3f146c889ae9fbf04947eec319125919766c88d7a8523255c7ee89570cba0c944b381f71fbe269c06882911fc313e427d85a10b4614dc4d74fdf92ae0c944b381f7008200b427d8c71135e3f147f08619019a3f7a7f0c1251fbf0c9c4964fdd84be0c944b34fdb87060fd27ecc1f703f6259c4b989ae887310d427d84fd087210f44d48f8713493f5e02081fb0c3125ce27c84fb12e53f161b38fc506de3f5674389a49fa7174415e8db49fa30d9c7de8d7a9b8f15742a68dc70c9d3f3e09280fe9f9b030406688b09207240c0bb8179114d1ece17d87b2908321044944fcb89f613fc10581ec920723840c588aa806b00d427f84fd011e03b401448f789f613fc10781ec91d3238c47b851311d1237e47f88df0592240a4e1c9c313613f267e4892e9b5b36b41bd8379136d36b66d689cc9c5b13e427e8e2c9387270c289895a9f932484289893c9f8b0dd41bd89a89f8313ec27f8e149f7f090412189409197232c4b54e758abe174473a4fbd84321aca7ddc4f909fe362a4c5c89113120eac4c54d8589f213f43588345093e36127dbc887124608fc48f4f3b91be22a40bf88f89e1f082c3064ee983fe080c4a04ee7840603341494e8789f613f422683649ceb3a1c1764e6b9ca2249a71cc5d10579312627f84fd1891232e465843112cd371e0b483cc9893389c6244d95895221526c7c4f910e9362e10881ce85e724f417989229b0b157427c854d09fa0e14685c3d3068933ee49688951216031c0928d0a8cf703c433d4ced871a1aca668cf0f1b1d1aae1c58cfa8a333364355851899670e2473a487b8bb21094433472587421c9243cc591009601141cb8cd090e3019c035847290d70e041c583f490d300dc6e34867808e012c22f4865899e2dd2430c26b0125)))) (q (q (ReplayFast.packedGroup 6 0x38b44db80cf139a231446c802d1b8a00e2006c00f09f2387c00482cf0c622114000889b05a6003c0558e2d136e033c6d6865d092a0ea4358800d122605dc72688ef0c4a186c6e688c4801b003c0558e2d1b5a0004318889b00120b3c422865d092a0ea416989b7019e13e427f807b02c2231430c8d03014208e40e7894b04863942000c009001e02ac71682d30002135400680cd064a25a2006c2d30002002400780ab1c5a36b41a9865d025a13e427e8409005a18640318d030cfa0d1400780ab1c5a0d4c16984d513620ea41e38899013e0034231834e88130b4c00084d50012003c0558e2d1b5a0d4c32e812d059e13e427e8e49068a18a44228899075239cc30c4001801e13e427e87590156003c7168dad00120d4c00040398c86069416940018cba0b4c09682cf001e38b401c84f909fa1ac41a2806b078e392c422861900c6340c344840913622264726890f013e39bc00088bb087619ec4754845805a00bc0158929110119767e088de8c63003c05584f909fa3922004c00f015600241698e2d09f213f41a283c71136226426a849f076518a646a8161121d0026004809b001e36141d9400985a6234c00780ab1c5a36b427c8e430c5238f432e897f0012387c4d94009840e0b4c063802b001e010c6e286250056186431884f909fa0d141d4809f001203fa32ec2d3001e02ac7168e43018e00ac2e188d30072173c27d84d512f6081c47483531362371431284630cba1ac445d806b00f619ec45b845b138621121a9c353001d23a6169800f015638b4063867911d20d4c4d848e9810600ac27c84fd1b8a1894485462985a6031c01588d3001e02ac71684f909fa0d1470f83a902c219e4041809f0c4a18a46e289b309aa26c2314c8e9040e18a2496c20503fa080c4a78e29130924a64448e29111d23a6103820112f638a44a4406d808e01b2055c00f09f213f473380aa8c3b07d44a84097834a025c14640ab801e187405548e7819a031c446466b825a047c47740ab8aaa003c335800f05a6068401c8045015632b4043808f02e1237e021804112b102ae055800f0d6201d42aa855f003a3f04192831b04fe02ea24ac495001d1a167e08d0e815702ac34248d3825a1f36095897e8c1b07cc3068d0e886f033c21b468589f2157400785551f1902ae342800f092a174427f84f90d6201ec2ae80ab039e0afc72a4685801e1ac403d835305a6157427c84fd006a0d140558685193e22dc27d88d311be1f340bb88e891a713e43f948b789f613fc0f646858ba213e427f82bb039e01ec35842f39c723952169c2d3001e0bcc1ebc5d1064e0d9e15e8e5485e718741b342d38d0a003c27c84fd1156399c30e88b7126213e427e82d30196239c44342d385a6247c21c8921035e035c1798c93126600d449e893106f208040178045007213fc27e88d3110e021c01480eb11c2048c1eb82cb059224a418d892491a7248402088f9127a24c41bc891f040200bc27c84fd0106234c30c8d031217393c1a248d3992624cc097832512490bce49e893106f2231c485888701960bcc4698127025224947bc893291a70b4c48f8439124206bc020893d040200bc01c84f909fa186468188d311f21d6472648d38872248406b8045011e19ec47083d705960a4449442f39262242c44380cb118e24f41bc82d3123e08040178045007215542af854d05e616fc7db82530dbe234c33d88e1023a13e427e87590d75234e36f8887118e23e472c86250c3604a4469490b89fa13e4473c345078e24d2469cc9312650b4e49e82d3124a081c30e893106f213e427f84fd192624cc09788b71b523eec4438239068a387c06583a9125e010c35d48b78aaa153417988958b7e1e62169c93d0c3a24c427c84ff09fa084c71481cf118e324c4998129112a3924016823906f2157c2a6888704aa032c63b8fd705a6248244ac55d015612523acc3a906891b660fb824104c237f2346c2c91bc51a16007861d001e02bc2aa866b8aba0d4c1fc436782ca059c1b3465d89f213f41a289bb07520f1c7378898863b064418e88928c9315542ae83f88b7713e427d85ba8c770db4746461d870a1ac22ddc5bb1949137e27c84fd1ccd125627c84fd06890d9e2ae84f90a9a13f4685435389f2387a147c04701e218ea037c55d0aaa0fea007c00f11a6373447389ab001e234c0b3806f125904f60228d88818b0e2c72b406f801e234c0bb817f121600d445b406d81d632b202fc5b70a6d00d60228034806f13ec27e8494801f003c01b897901fa080c0ff89671fa6251a007c05f134e00dc4bc8127001e239c07380ff0c6a01b432680c480db039c01f89a7006e25e4093802d09f613f431786350c7218741b38d7b06d626941b2843502220b2447b8956801f017c4d3803712f2049c016804700da04f431a84df00de22dc01e86190c920a3c4a3861f01fe242c072800f038218ec1a988948c7713fc27e80331f710a3e02f89a709be01b401b806f116e03f42e882bd006e03f47e98967007a25e4093802d09f213fc64e8e3303a6255c4d78239051d01be09e8635008e00dc4bc81270c3e03fc48580e50cf601bc08944df81a2033c4b38329125904f602f89a70c9a04f4062c0d1018a18ec4b388b712ae10e610582d384da183209ec05f134e01b401b8979024e00b42aa854d0c3a010c020803d134a) (ReplayFast.packedGroup 6 0x292c0208aeb041e14042818b1315ca0eac36d823f15ea035c15340ff80a227ac3748715075636fc589405580822bac3748055164e000c397405980a227ac02b804115d61ba42bf85730af20154593805906fe013c58f80030e29016602b85790afe00f452586e906822c4c02d86e900822bac02b85730af20154593857f00a227ac00183ab0e29015610783830a3a14ea028c03d14960134732404f86fe0df458f83ab1625013601e8a4b00822bac1368af504b60134027805100aa01643418ae501fe08e432540ff80822bac02c868315ca00f4525826d15ea1b8411e8b0680b30104575803d149609b457a80570aa223d447980591d1e15c42b78c530c9e2b944f580e5847e1b72055cb1300c70df41a040598dd20104575851d164e00f452582790cc62c3c1368af500b2168c02dc3e1163d016638083070e79015e01e8a4b00ae02dc01e8a4b00ae036458f80d313d6035c57a807300822bac37481e903de08240db851f0a3a2b941298b270b7e08fc00186de80af00f452586e911ea23cc02b83f10125000e00185a315e9015e01e8a4b00822bac37488f511e609d413840038b4200f4525804115d61ba447a88f301ae082c13682a7000609c4648804115d600f452580d704da23cc47a86e90006147c04940038b420104575803d149609b410580d7054e09344f5803d149608e4001804f00a63704374800711ea23cc11c805904e2091c02b40598472092c02bc1c115c900de7528db90c3d003e006800f006e23840b488f0806f003c006803702ca05ac49a4037801e003401b815b02c624d201bc00f001a173c2e880fb006600dc2e785d101f6003c0b480570316245a02bc169006622fa01bc90311f100d64998035118d00ce01984ff09fa04f201ac4310001003e00680010672003c0648035006e248c4b68167119500de02c8037001d00d60078035006f032c006893101920ca44b4403580b2003c06480bf11620f8401b813f071600d402b4059865200da02bc5c30b9e0f9422f846a806f003c06480bf001a22ac49183e507c2003402e84391f9224bc47085c30b9e13e427d893908be10f441f4035801e003401a803709e2139c49a4037819600342798930806b170c2e780350982116201ac00f001a00d401b805900ae238427688f080b324cc27689c480af032405f800d09f213ec27a88ab124624bc02e843908763f2441f4037806a003c065800d0aaa157449889bb09ba0fd201ac00f017e032c000803711d622ec4db83ef137e063c487803508622352007c00f112e015c44f8883001a221c02c888502ba227202cc18b07de21fa02bc883001a221c44e815d00c5003e441800f1102039c02c806300ae066443f4057887a0004196800d110e015c02d8e0f069e066c33e88930c7a09e4088888b05920c644474063831e221202cc00f1106018c43f80ab11320344446843911162204073800d110e0164191868d111d02ae44f806307ca21fa031c89d001a221c061888d02ba018a007c00f11320344446800d0652221a007c00d110e003c43f80c3111a0564031c31d1109003e4418035110a063c055400d818e03040078e4b10fe0034031888281570f9444f406387ca060c44f400d818e003c0068e4b00ba228c060887f0872222c1f088970a2602ac022867b00c502ae27c84fb0e55018e00780c7018221fc725888507ca05f444f405f910a05ec449400f801a033c05e800f086e021c21c895b00c602ac487805f02f62662055c4ff09f236a44a48001067215742a68dab04723e940564063819e003c27f800d09f236a44a484370872256c0d780450066021c65680e500ae016405e86470c9a18d405588eb0c42018c1648999062e25ea055c03300da03fc46a406380b202f41658620801f03040078063001a13fc27c8da9115a00cc2aa855d07fe02ac68380c1001e22f40008431114a05ac45f40ab818222e42e185cf09f2229c055838b082a22f422d843b034620e2055c0c1114e003402e88c309f213ec05588bd1c6a10ec41f85131f9622ba055c0c1114e00040068059017a13e427d8fcb115e0d4428986870e5a195467c8db71165018e00680c1001e170c2e7803706fe0f7c45f806308b2139c2de8dda80c70304007837f117e3a1c45e8001086205ac452400f801e058c1f2828f11e2060c4e7400f810e003402e83e5001e018c0be891c80c713fc00684f91b52021c1f283e1001e02f40be84390002170c2aa855f0ba213ec47f88fd121a0d440d7805f0a261a1c2fe82ef120e205432a8d8f05fe078202fc26f0175003e00680bd001e246202ec38d0b75003e0bd80bb04de2682006c0cd11ce3f340678969001a060c1f2896e801b239414783e5120205f44b7400989f213ec02f4001801e324c00784df0012000400689cd03f63f044ae400d801e02ac27c84fd1c92000414881fb001a002400780ab1c5a0b4c031895b09aa0172031cfc10011017602e805903e613e427f8fc11192222c68781cf0472018a148c00d0002017402c81f30012003c0558e2d05a613e427f8e4311ba1a140e782390c62228c031cc771c2500e606b8290801b00040048e290d090006004800f015638b46d682d309f213f400089b7139a033c00680391c920d1444d81610752244c726862b0d12103c2d1832512d500e6000835313660034169800f0156)) (q (ReplayFast.packedGroup 6 0x2ea387c0771e7d1b5e2318f7f095e319a363c6c70dad1c2e0dc81ec820f041c689817702fe296236ecd270dba0d9220dc5e90e0e106a384c07b0845106e20d876c8e0f1c1c25584af0ec91c1e3b884a90ed51c0617c82ff0fc91b5e36b87608ddb1b84376883d096e2142282c5051bf51bfe024820f00f9018e0318f15068d06d60da81d28dcb088417044b5868a1b9220dc4b50ecd105620d841500f91be637c84ab095e1eda37cc7bf096a1ee2379c7c90f8612a43de46ed897220ba375ca1b00ab015411e82431429015602a8a048dbf0c0436f46e984861dda153c07500f60a9a372cba3047e286236fc6df0fe11b8625984b1095a20da36fc2fb10211b2618383090ef91b1e36386c885fb0bf440887f105f21e6a17ec2fd0f120c143eb42fd85fe0bf43c246dd804a009c15946db84ee0f742b346d786121d32364c75f05f21d42363c2ff05fa1d2a361c5911c39199e25986a688ff0aac0e742cd859a051c23f866688fb0e9423e445d8c0e17fc6a7882d0c0a11743cc46878b163bfa22eccdf1b021b0c34385ff10ea01b42b583b3080a1e943bd880f0b0e0a2c22e8cc48d871a1c2ff885c8a67165c7848cb91b3a009c11981b10a6600ec28746b58452318a358c7f70fca10143f840df8ca6108c7a480df06551aae40783b28d1b111c2344689872a3382343c5ff0e8e14ea342c28b1d8e1b4a28fc4bf0a3d194e03c8d6c851b12bc255883483bf16242c2879e81df124c07781048017097c06381f71bfa0a34005865f0ca6077a33fc2bb055607a233ec0e70cd119ee71881148b4f05442d34665809206c424746578c8e12ac6a346558c8e12ac780464d82c6315a325c2110575191e2558d508c7b022c056463b871a108a315c62b0de518d61cc83368c6315dc2f28567191208d476d80288a27289c5048513146118ae015802f13fe280c21d89e489770ac41a944418976043c220862a8a5f14bc33f86648c5712ec636406d8552068c694405980b201b2314c0590d55188602c867a8c3f016473a461780b231222ddc05917b510b602c842c88fb016423e45b580b221622d3c05918c9163602c8f5a8ab301646c6453f80b23d121b0c05906c10cee02c833a879301641e4453b80b23d0a118c0590461147e02c8eb08a3b016462c44f580b23b02279c0591d55123e02c848e89e3016475344ed80b21b0a273c0591d11054e02c815289bf01646a144dd80b2389a24ac0591c0d120602c8df088f70164240446b80b2369222fc0591a49114602c8d228533016414c443780b23372218c0591a3d109e02c8d20881f0164637440980b231121e9c0590d690e4e02c8cf686a7016465e435180b232ba1a7c05919590d3602c8c7480530164014407d80b201f20fac23d03e90d2e12086c4868b090411e8a0086873e8c18282ff0fb10d0602c838b19e10cb606b883a8647010c31d431985523342026c563009909162f28cd283eb07d46dd41db85520aea0ecc4271e7906fe263872482170c442c6401b8622006a001c03f000502ce262887a809b154c69e403b8d62321a00dc22519d50046022804b07ee006c26583a107f2164439d801b009601141fb84cb07420fe42cb831d0022179c39c40118096011418e80110bce1ca2008c3230036012c02283f7094e332c36a8611002200ec059870e8077006c01d871c8023012c02283f70036132c1d08e91063a013400840b3880a0c62008c0110bce1bb2008c5e70e321b5c2028010809b012c02283f7094e0c8c66586d30d22195c00d84cb07420fe42c18e91063a0f4c04d803b1ab61bb4372856d043e0a2c12285a7037e14ac28587348077012c02283f700361264265401b8036315c390401b803600ec191804500960fdc25380b3009a0e54085870881670114025831d0d920114025832307ee129c02381db07f202cc1c98565065a1b3c34d847b028a0bac19081d91a250cb666c8d990dfd076e2c8860a83b301140238177021b05e4524410b9b2e338a026cf030e0d00ee00d83230e220114025803b0b3e3a440268565063e3472059c5db1dc900ee62b871f1e561baa00dc04b008a0e5c1fc85970ab60c7462b832307ee129c1e6801b00d60d0c01d8e810e7100ee1e6801b00d60d0c3908cd90d9e1a6c23c8f03028a00ec740870a80771a7c74086f88023012c024803b008a011c58e8bcd18522a4c085810d03b607641a5834d01660042191c04500960c742f38748863b152c2a883f8863301140238b1d152605fc26d4317830a060452542d381e2380c69c42cf87e63d5a148c1350226045c2288dea851f0fcc742427181ae34e41cb826a84df00ac05f861684a701d4039853e849704a40678e1a83c30ab416041c18766118c40241af826631a20d1c31b1aa904f602c80470d8d03fe2b283d081cb06140cb8aca81571b4c3488ece80b716142d340598e823afc39840578862309202ac241173101465968da315a1013e5bf8edd1551013602480450aca15641434003808200f45758a4b00ae013402889eb00b2000c2b8857718a62b9402780d71e35000e02b86e9000615bc0558055163e015c001856f00a227ac1d5871280ab0104575805900ae000c2b78c5315ca01444f585b5009f039457a4003807a292c374805b00a227ac3748055164e000c38a804f01fd015602a805900a227ac0268057007a) (q (ReplayFast.packedGroup 6 0x5dc57747b7966e060455d47b5808600fc58a479f8312060c588479b823e04ac4f38ae10dd22bda3b5c79b0ed509be3aa826e8f37047c0958aed0b462c0a3a6c74d1419032e06680ca8f13032c06880c913ed1e160108ecc8f03060459241b983720aca3bfcfb70eed1df6127888d12ca1ba44a0473b94e22b7c0cb8b7c83ff1cec0ff820717691cae16382cb1781014639580508ee3008c0ab476d886201cc0ea476b823e04ac57d434f81f60d3a3b4c4fd1a211d9e5b085a31719078e16481e28e7b00fc39e4741837200a2392c03f0e811a16066868480a301443928a4f032e2ae2336c66d0d091d9655d817d15e91d860bb818103062d1a3afcb0102fa2af204bc0cd012d1be609286f88eb329142d18a4c8cdb03443364755840a07f41018749173d1d3651285a3144502d601e80810056186c05a862505160272137c74904dd025604a80288e9706d40e984ff0ba91d260f98e230a3509be0ff8207173502d605a826e8e83010c0208ae68e7b010401e8a368e772e741008bfa8e731ce459b819715751ce60c8818b15dd1cd626984d517d51cc62a9822d044a3a4a397c20706b118b65618181168504760938125023a2b32296c52d10d902d631680b48e571c943958185030228ca396c1c705aa0b0a065c0cb018e033c50740cb93e6032c5ae40c18182297c05f89f28dff05fc0c18a7c8df304ac08f8a9e8de70114069807c8d0b36c46d78a788cfb297c565819916c5030606380c113b111c61c7847087ab0f54211466f816e038a2bac1250ae919b60618a6886d70dac617437d80960df403e46698e161a0c16045ed9876135461f4049809217b2333c03d148518e611f87768c6f030c06489d48c67182c238831b1c611326264847080170904005462f830e05fc59345ed89ce00a40d882c08b9b05fc4f545758252047456c4557823e04b4551454f8302293221ac17f030a2c421c0c0d90b490d661bd866c85bb03742114111889e046207ecdf3022503a62b88f768107020c07e811109a603a446b816102fa2442088c0fd010615d426689c111b613544e583811cad03f60418575099a03f408889c109aa38ec4e54111899a13442698e3b137103f604180fd1306134c4be40fd82220d640888083138213544e589d101fa173415e82dd1ae623d216ec993024a158c2a7867d030205fc0bb86371346230448d866f0072058c4b88255114209043aa8c828223020c09285750bc2179421a82dd138213544e5844d11ea039c334862f0c7206040bf811113462304164831504f2257a16ec4d109a626e4226818311d904fe37c86f28107020c49d85e30bc2177c25984ad10bd04ce09b847081d3134c4de40838266178c2f084cd0dda04cc2f684cd0aae04fc16e83a913a205740b381691236236c45080e90196020c04f86250c6619a419389828aaf27442f185610a9e177c252816907a104fe09f8e5c86b3178c26685e10dd90b762f185df099a12944e884cf138d04ce19085610aae0fec06a83f506b2172c2e088670bda13343428133099e199c16e8459027e01f437f85e10bbe182a37fc0d50bc217342ab854f0bbe0a8c2df8869064e0aec3ea46678bc617842f2866682671a142b0855707f603541fa83590bc2153c2f285df099a268c396832713060ca430585bf0fba0b1c16288f512be04cc37f472d93460bec2f085df0ff91a162b0855707ea0d246a584b313460c042f2881513460c2418385630aae179428c832903ae09fc3bf42dd889a267c0d7891505ba263a333c4ad101517b62f68321133517b64e0819b032a23b40d789108b7715842ab83fa8b3315342ae83d08aeb155c2b083f48a670adc2ea451b8a3614cc10281f7178514ce28d8bb903f62f5228dc1f9040e080c5df44af84da0cc610581e881bf3a0425180de83bf12cc1d940df8c0a1e6406f83310c0e11743c383b30f6a11740ef86d30ccd077e22e85850d22077c3968f6084330c24183878083bf1a4434584051bf23d941d740df86621814303845d01be1e641d9858503be1da43f4881d0f2a12cc6cc856d080a1a120efc4af1efe1b5c36884050d2611b43f040df866215d42f2853301be0bdc19886050c0e117410c81df0a36196436985ec8a3705141d9865702a220841d9865509771fb43cc88570f2d0866302857501be0c846f28eb31d7a328401280771806396a06fc0df097615d469f860519423adc303807308463acc19882eb1cbe01cc02640df8aea34fc75e80251d663adc6a48e5f06623a0430286070bfe05440ae821919420734285859901be0cac7a48df71eaa04d469c851b0bb6116a2cccd491cbe377c3878e8b0a36176c427451b899639da1dbc7870d4d0866482832b1d2e0864285433186620c3469f822f1d0218142ba84f90bca16647598eb7076e146a2ccc4f90bca3752198c30d1a7e32c41178e810c0a17940b18331052a1ad2198c57509f23acc75b8ebd0662146e2b385990a3616ec650472d8512026c35a45bb852e3ae225dc2e905d612ec2e3855b1dc912ee6638c4d0b7509161868cbf048a34fc25d472b957e2cb40bf8a528e4b1c940c8817b031a28d2392c05102f205dc51f471f866e139a38ec59b09923ea22d2c38508450eb62b586910d160eb47b285a48e33089427c85790acd18a602286288e2b0e146ef47138aae15841fc4711803a) (ReplayFast.packedGroup 6 0x142139c273055b193c6e9810684e716441d0857307a508063578273055a0802170c1e705010ab630282ad063621f43388301060e1f6a156c5910842122c0a785e305c20a6c2d98567055a3eb415d42e18842122c302832b062a21f4170850a8a2b22341f7835f0502079c26e450b85ee164466a85bf04ee08b429583f909ba0d241af851485c315bc439420184e6108425386af0296181445f87d504020c9418d8591028a0b842858cd50b7e08b410d84dd0a421dd413e834906be075c28c87ce8a43193c05b8f508a173894441864f016e08347a842018d5e09cc30287d5029622fc21085910916129c2f1850b05360cac17b82010b5e335413b822d07f21d3c26e835f0f9d080630a82f70b22108442c81450b7e154c2b783470402148413c83ef0a4d14861fc8281037214842ea4201840216442df856f0842129c3ea85ef0daa18fc36986ad04b616842ee87cf0dba1d2c3a78f99015e193c0cf80cb0c562f943cd85ed0e3a34aa285c6050faa0d6c18a867084e71abc0a5850b04e51da651686e91765142e20b841d086204e464a82d5020909ce357841d0862105c1d085b71c22052c2f1878f0b62098c139822d091e137442c83df066e3a6c1a385dd0ed214cc285478f862a3842071c0a701c51abe30281450bc60e8474786af10f9145628a887685c30d6c17085ee8ce3307460c84d516f10d6e18083090f1d0b86367867105c21ec20f2c3a107f20d6c1af807d09ba08b40f2474f8b220fe468283490a5614642df81d70aa60a02170cca30e9e0b82357c8190f461abc3fc48bf80ea01e40828430909708b463f427b8b220e842f184130ae20f34775827b0ddd20be6048b6f09a23032254cc0916de13546024421884212a426884d3186510865c38b8b099e2e0a20fc421083e01f2401c4d514511ef61138028895330e426a8c3c851b0a3442584a90f791e4e45d882f16f11dc6537819715b9098e2d5877084c3134c610425f84c2097c13189d684c309844ed47018f261c044014753847e1d4a3b8c5b10acd02563b8878501e2025245ec38f071616fa45dc8bb030205fc54648bb961a061452440cd963e060460d40c7819a031c50a48b7916e2d8406489f8916f03340638a1286eb04ec77d41e583ca0a021b4c00106ea0da44da42ad85560ab411b85588c8f16447ca45438ae23bf226cc4d90c22191a135c39704d6150a459c59d045e082c14348998326299239cc739113122c60a38656915f315425248ad872e3e22451c8a3127623ec0ca892a911f3b4426e44f3892e13ca3a0cd710e811ee617d8f328c9b193462a40918122223a385c70b00dd1c761bc87b8873f0e7c38e4557824a155a216c3851ce10e661cc8f20816702cc2164621808a18820ecc39f03b1229e2c38d8286c3176c1b044f38bc613ca276c56509d922965868b45031e308244cca7714720634528487f94c2226443f48a3914605f40c489089147268c0bd891a9143225c530818903062c32072cf0701ca28e40c08a5e913b3f0c4f448998306061c52448979f4e2e2a42fca8102fe2bea39dc3e50d09153e39d84350a9d20d60f2827e8e93010c41a42c78af60f52100c74904010b1616382c515d109861308a068f7b0a3442f47758b3e1ef220dc41b0e0e1dd2449c6cb1715223e13a8c8c86870d0c447881b05f21fea447c3430f4922366a28e9b1117314c6fa46cb99fe36cc6ca886284f70ce4000827b04ee0ee202dccab0d96016a442c12b023e2c02441c54b0aa609fa440cb8f16c6168c5c2487f95322e2c0bf8b2490f708f412089f08e8308240f882ab057508461088866811b012c046835f0e8121b62c28def0b5121a62b6877690cf11fc0ea486193da278c0c789fa8dff27cc5a886e916b11b6e0d584688c5f18bc769467d8db6024a31bc6ff0cf9030631b80c08dff1bfc7648af484df09bc5b3485989123ad2217cea1085d215e41b817486670ccc2174851836e07a2342c9031e7518de06686368cdb1a1433642b385662b0452a819716810ace159885114890ace0c8818b161106e60dc82b303760a023b2c3ed10c10436086817902ee28e2086ca5f03162b2a083c765020e04346894851831a2a22422c177164920fe0c08185147920f656d819714d920ee5ba8ad7031a2cba41ccb5b031a2ca2402c3a1072e1292317c62f100a2932044c089015903fe2a980fe8e3f185c245871e906f120c2524815902a05ac2cc4835807e2c62417c26314d920562a6855d079911fe23f82bc8fb31f645b9447f88fe0b0a1a7c5d10b9e0d3a405c4e705791f9e30184688e3f053c244871f0ba910f627d8939124a24bc47089211f9210f416487e68ccf00fc333480583062a6a3fec2ab057d1fde021803f15a911be03a807108dd1fc628d87250c351d36018802b0e991d960838ac48eab3abc3c2426f8eca060c0bb8b38840309bc3aa8b9304022f523b3c76717051fa603d8de08e1738bc324420b84161c2a3f2c54d0abe095a3eec54d0abe09523eccb590b462daa3ebc5511ae91be62a58f22823b1be408e40158cc6167479a4013802a004c0ab47c986a60fe23e1c9490dd222623dfc5a3181d1ef6141856507f11ee61ba836f18451dc600f8770805b00b4018802b13bd13261c584c88f13083438540cb81961e22333c0430ccd047608e8a9d02422a923dbc7b702f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba074c2a501d106c60d88a9483c724dc0f189bc84e72cd40c68adc849b06e40d680390dc22d3c4228b8a83c713544e341b19526135453641ad807206b40f181b90c2a20bc1d481b102be093408e86e10f022e2a126c1e50056108418d831f116e09c41208707014230f45fc862504060c8c43f83e1186106c62108175082606c2074c3970b2203a4151837d07f1078e0d681b908420e6c0ba80ed049a05340f180d907ba02ec1868d17048a34fc2e985b100520244211424d837206b4210839b02ea03b401c8f81049909c65f68be909a22d82126c1b9035a10841cd81e302e907965178a2b09a227e20f1cdd310fd06b60d6860a8363057c71586e100ad06b601c81ad099610820d6c2a10ae600e40d881b9063606b40f185e5029208a469f855883c7078c3c2842c835b05d407681ac83c7057c146805780ae30f20dcc039099506c601c84cb0b6e0a842d08239051a2fe46218bed171630f4773820306f614ba08ec273184102ae2cf8718811702ac3534039807214440b8808b02dd03be03a8f70811712646ac82ac8073022c077808b0c163a040458039084212a408e831b0c160c9424581b91a32179c71288830c9e314c0d841b9863619c426f8342823b00e4210848b029e052c26f811d03720c7c33881e31d0215dc19d8eeb079a009c0af833d1dda202c0a187d505320d6a0f1c1b9023a00e4210848b09be022c2f181e30a2215ec1388f2c83c70c7c3388d5b1d161c3c6cf849903c506e608e8039084212240a7814b09be0cac0dc857706760c54116858c83730cac01c811d08421224245814f011606e4305857b0b1a0f3413b8fae823b022c0f2811c83c70d6c0f14219880a086208ec039023a0c7c33884df0116080414a827b049a3ed44128405186509361448421094e2094202824c84f71aa440b82fb0fe908061a18670823b022c08e81e59d02182a0eac80313f1067e1b78c26823b04740af832b05ee00e4210848b0296051425384a90116182c0dc859f0cde34640ea85e70206154c2b4879904f60804295853703ca02bc1408fb50d4e1b4c36a86910c7e3b3c26a819e850328ac1208280840310842458d190b3e057c24484a90bc614542ee85d5056e0804155882517ca10145ae427b8842122c68c877683ab12a4082807703aa06c63bb81b104f60aae1a284d510f50a065f28b5e84f72f9437f420183621dda0dcc20106550476045860b023a0b0c6ac886700e610c208ec0390842022c0ba832b0916052c26f827b0c9e10c43b680711b3e0c542cf8e91037204741af888e823b01d41a38aab023a01cc2a0866d095231ec3cc873d0a361d9c2f68be50eee168c42f823d06b22eb213dc0390116182c19584210916137c68c831483c722ec7d9850b05f6078a126c86910d9078e2318806836306c45088243172d06c6120823d140500e601c808b01df1264305403981160e84329803902de05c424880ef05ba03741f2807b02e205bc04581b1015a007c6e983d308fa182c74081ce8363356430540398072022c329814b022a0e8420081e307ca0f9c06c848f0b4a18ec69c822d19aa15a40d8828904f630841188fb510da1aa2118cb8903022c8a0d8c22d105e194c08a827f03621434118839b049a09ee25982731f6a06240cd8ad8849b01546eb876880af015c55b41e38072022c329814b03c6377c38a832500f60a04126827b03820aac2cf822d057606c4143424d8742178c14a822705c206c433f810502ea09342b3859703dd0b8611383a10bc63ab40828175049209340de85670ba60f8c24641e38072022c329814b022a137c19581e30736182c0ba85e707fa389417082cb0f260392170ce8105c21b1c5158c0904862ec2170cbff143e1ba45d442818742123c26e84891f61078e01c808b0ca6052c08a81e3114109ce60e84d116f1078e045814b00720cac0d68e2b0742178c24483e307be0cdc26e82270ace15f430541ad82ea0ff412740398116194c0a5811509be09cc18a839b05020f9406c83e1007209e4247863b063606b474d81e3096612c442441e38e4a078c5c580c718862fe428283e883c72e245fb8a2d18822c8c6168bd3110a031c01581e28503137c18a859f07420a04757848f07fe0c7c116837f05c20d92140c08b07be137c13983150b3e052c13d85e306360c7c2888e810bce3bc42a9871f11160a02288c08b0c15142e23187ea8a0b00ac289873687d304bc397439b81ba0222090c12115b10b2e231879484f7194c45f810505ba05d2139c08b074208042cf82319b26182a100c4df062907d63298f550e120b620e0c2a71bbd022e26f808a837708bc1868cf481533eb411b81bb057502461c2837f066d022e100857104e63bac6ad8421015202440e085711dd602a46ad839d07360f342f1814b02be1644045829b1096150c26e833b07123dbc377847f05ae1bca048c273084208042b88eeb0152356c04881c1846215c4775839b0bc6022a048c20104e6356c25486050faa15c477580a908420e741cd83cd0bc6052c2c8853901160a6c425854309ba0cec282838904f61bbc19580911b2220a42888671060207045e88bb117d22c8416581f4811714e42c88571079a3994045804d0dde0fa46458e1f0a6239b2139c413040308040b8827302dd11f615d8df50ba611f4249408b8ace022c7d643d38636) (ReplayFast.packedGroup 6 0x17ec3718059024603ac33d409989f213ec29b85b70abe15340b5825509fe13e410a81610ba2026409682bb0a821bdc02c409989f613e42a6855f02d6095427f821502c236441c1865d013201646e68122813313fc27c821511ee14c202cc3730b1a0004018861909d2340c73585731f7e15d201fc05907ca026201ac03f0c0a192401a803f023613fc27c8d77039e357c2518995025604ce3be862d023b18943bb403f806a15542a6803f023a22f412c411d8abe15340b482550ba213e427d85370c7e028e2e884f909fe18ec0e9403f806a192405181330a9a155401f85bf00020ce408e8ef5087104760b1873a814700d401f864906d6028c32480350c160dac0a084c9023a07ae2bd816c823b00d4324811d0abe153412880350c923e44052812a814715a43ee80a302c63e441a7411d8716376a01fc649006a0e3c6bb86b2806b0f5c2e883670c3a128c08d86490ba2196c2b482c1006a18140fa40358c3a046c32d849d09460b4430f86490b86173c2ff831b006a10b40b184cb007e1884282403f8ad213e43be85570a9a15542df8373000200c42af84fb09fe0a0c10c81eb0c1a00fc68483451082390c2b9811d0756102a216c42d02d9196e27c84fb119d0dae1b5860a885b193c0008339085a26722ccc5990c1510b6216817b030a22a2324c4a10c3b13e443945318a6218744a0463f85823952037c64f00dd18ee2b482bc801b0004018800d1a1118e649388b5030e2642316c48b00020ce427c898b104918ae103899085eb174415e82f50916000419c8965128a22444c58752840f13e444f86e9129907ee315820703f6254a315c98503f22582052c0a502c60d3a313c4b31b1d189611e8241111110e627f84fd094a13740b6412b8c9e1c2a092c1250256233201ec03d0872237a30bc67902ee327c47584d511dd150e3f284f90a8517b618d8c508b9b13e44488639128917264c684d1132116662e185cf0ba2129426384428b1b003449180c9110d15ee41b8163091515d60008e590c4e243a2b9c8d1110d08662e48219099515a600083390a9a13fc1098e928aaf003449880d1124513a600080310c323424681893111f213a444345418a823ba40fe8942824719ac091412d825a1f34499403d808600f445c437380020dc41b989b685a323141684543923e249c3748886825b04bc09689248a833ba44b141239266048c470403f808200fc471453183fa07dc49f452f80d60194211452788d200e2099c5550a9a04ca290c5931a5d10ee5f0843b15e114661ca8c4a8a2b010c01f87b50fee135458b45138546107a288c78b0fe9112e01583e8846f3eb43fe82368267112c099450d86e21b12285c5e3190114161f7845a83a31be412787d70cb6074226fc7b710722b2a099c8bd026510d6548843516f90b6603c807b05b10bf617e8bd886d717ec195427b950a2c140c58b3e849b0de41bb836a824309ec126812116c9133e2db83df1e9d0bf63df8c0484ef09dc1674219889e1924148411d823a086417e44958ede0a2c3cb42c58e560b1457f43cf96da12541e7448f8aae123a25ac2b101f512662678b5e891f15d42478123153909ee096827a85fb1c0417e86b1080a205c17c87a0868b0d1425a86c688cb0ddc232449589a2133c5b543cf980e13545b8429f853e208a14ccdd9079e1af468640639d86018a0ebc1d7021506f611982af037909ce139829916f5124e1568b2d03362ae2248c0810db1123e2ab8575154d0f9e015820304820f9a245c00106721662244c4950925073610981cc88fb17447dd82c08863118c40e42ab855620ea216c8f9032222aa20dc4630f750ff6658877284e309c45988b77031a2b621f9cd6b0f0a202a1f1c3e307e62c2c0c58a8a87e706340c88a4687a70f4c1da818d14950f9e06883c3080a1b121a5c203069506ce0d98d8a849309245bb82491662064453543e394ae2d0c0cb8ac287a706441da43cd830a064459943c381a2080c35d4273853209ca1daca8f168e062c587436f969e2c940c688a486b7307c591818d16990d165d38bfd0dd22872094c123025204bc54f433d8192030c4ed4323824604a455042e186da0dec60a42c7858e05ec39342c7968e061452d429985320b1a16ec29b1d150b1e3b08ac703122afa15bc5530ab616fa156c18f032a2b42155c2ab02f605dc58442ab96820604560429982f605dc587428d87e6035c2d98764850302446ed42719afa18b2124c249168605e4545424982f6061452b4039849200e437684cb139d092630b8038842327ec2e689dc83cb2a3c587817f16f506e614a80ba835b22ec41e8ef6827f16cc195411d8dbe3cdc40840578ed6342201cc3b3035a06e401c8171084218146ac8c5f00ad03865a68b8902ee2c8a02bc3b505ba193c1bf83ff0a96179a01cc1b9035a00e402b8421105e18140ba81e5023a03841388d590482106c6eb8c3c823b108474083851a9e0d1a070c0ed063e038409f810518be35642f38e7f1bbe07042a8811c827f01e41638652823b0dfc7c08c6a80af06e421081ad0c0a38ac740803902be04741928211058604fc02b411d837206b4124882903720c6c08e81ad1d0200e444986e10f01092621080dd0bbe0cac30a887f07ce0f7469c867d1a320f0a108c249042109ee091812f15990936095811f15f906b612681ad1ba6)) (q (ReplayFast.packedGroup 6 0x6c112829502660054128437f8fa2127466685e686e7051c67386750dc9062e588818b15210dc633a8ce682f32d6c53b8179166d0dae59d8af9031629fa1b4cd6b02b2361a1b3c5911c5504961e081251bb50d660fa856f1d31049673283dd024a193a1a6c21b06990d3e15881491a650b8e10f828b114d041e2cb8cb901f632dc4284013820e06b41718012868b129408342f58716370a179c27709ed0b460238d1a859f0ffc1c083f4858f01b406f42ad9ab215f4730429184e617fc41642738fc209cc147c6050f3109ce40e827308c61fba139c81d0b0a1102135c17102de39946e68106845709ac65a8ce4819b03345c2405f84561ef201ac27300be00d2146c3531f5200a2046c30901190a0e1808f8a84ef180c24b84a110b6127c250882b04ee128425c8cc5196a1b546cc87f884ef128443e426b8b161522000c0010a15099e000827684c700041464259800214ca12ac0011c2d091e0008f7c848b000413140958002025210cc00104d5081e000867c83f7000412241f5800218f20f9c0010c6107ae000829083a7000414741b380020ee2099c001059d04c60008558825b000429f412b80023a12092c0011d1d048e0008538823b000463e40f7800203da049c0010125046e0008c9681f700042b340eb80021752062c28b04cd02961d08ed8814729fc53a82c9147d027e25c8518813307dc0fe8b90811b0c1c3c1407f80fe2a0c0c38183148d01fe6b28b8880df066c0c48ad6806b09cc01a84930ec22afa02fc1890925017602e805f032a06240ce8a4e80bf01741638b35032229ba02ec05d00be2264596405f82fa061c529405d858e2dea02ac14507a500fe2448cc8807b3d1c098403582fa0ab2019c4b108d9003e12381b2801b050431940098b8e0232000c0010a9a179c30e4001800213e439940018b86173c2e88649001e0034000816b02c2059c221800902363eec315854300660c9406282bb0bfe327c22c86ec8067046c31584f90c5a0ecc26987c28013003c2e180010c921554004800d02d600fa004c5bd0069000600681670012046c006800f0c9200cc251816b02c20154062860500020ce42a684ff076600f4749807b1ee501562c680010672153427f8d7b025604cc74981f31aee38fc096872309d100f627c877f0efa02642e440338cb600260068167006600340078649000200c419c85c30b9e157c2e884f90a9a13fc27e858d02c20954221803f018a00240918e291d26074c629812d03e604042528029084e0ea403f83e106d2115446f86191ba600f430d8d030c86027c21e81a509a2226a004c033001200fe2e885cf001e170c00681610886192424584a4807b000401889d313020d644e4403382d600360198329001900ce00684f90066046c0b4803d0cb600ce006800f0c92170c2e7855f0ba213e42a6803304aa00fc051877d05821734312820702ba1f1c22184ad0ead00fe2af854d0066095400786490ba213e427d84ff0a6e0854160800909161f1c3008d8f096625bc4a6889f00be1d4a019c169001b00cc006811b08fa3952006c03f0c92003c019805d0b8615540b680551fa6150c0928d670a861f9400083390c160b7414d85bd1e1e18347e88e41001a18e4313820680bf00044df83ab113d01762aa855d00ba3f6c7de403f807e00ca02ac325006500fe27c84ff1b52174431f40359ace182a019c55f09f21534019803504aa00f6051811c806b0bcc019800f0c92170c2e7855f0ba2058c2218035007a028a01ac5d10b9e003c2e18163088600cc32485550a9a00d42df83c10c0a129201ac55f0a9a094400785550aba00d472983c106fe193c1ff40358abe1534128800f0b8619242aa831b0bfa182c251806e8067003c32484f909f614dc00480350c0a174427f84f90abe153412a8215058213ec29b85a1000200c401982f50a821f1c3008627127225bc4df80550dee04941b88e36807b046c36684a4806b13ec27c85370c0a00242e885cf001e170c0b184430c9212941d980a51e7238fa019c4f909f636441c18e44801f00d41948035006601741ef8369007a19240fa80eb018a05ac0b0812d0b7a0c7c07d8fbb0472046c14a85991e1e00fc1d481fb001e1aec02f888681f700cc0fa80eb0ba20aec0b08c9f0e7503ae0fa82f2807f15742af803e806700d419480350066046c7dd81f50ba20aec72a40338c3e00d43248001067207d44b9803302d6058440a80eb1b6a3eec0818df3081e129421380010672130c1f78469072103ae00083390c9200d430f81f5006620540b0816b01d622bc23440eb8a86174415d86170f8d00ce0f58e39063e058c0758f910b9e174407d80330d0903ae27c83b301d639ac3d6884083eb0c9401a40eb8cf223e202cc1410c5100d6324803500b205ac0b0849d02ce07d41f2842701d61a120fac11b0b86173c27c84ff0bfe04cc0e781d300f601dc080842709960fbc427413389f204ca095c4f91c5204ca04cc6250131016601a816700b1026627c877680b300d43248001067215542ae854d02c2016406284691cae205445e84a51e26182a02cc03502d6157c2a6825502c2192427c84ff0132016409181d302020f9421341238abe153412a84f9023b1df408e85cc80bf1aec02f40598aaa15342df836b0a9a15542df855f04aa13e471481390efa18b449686250c16) (q (ReplayFast.packedGroup 6 0x7a42ed86c100e22552064c0c90695030e18988b2816b030c05a40e9885a03a2035c06b03e5089e42b816c843b0f7404641cf835e073a0f5c3070f65078617d83030f19064e162819283bf1b243d541d386120c0c3fd41cf85d20ac46b141cb9f26182a0c9cbc7058a2c341648bee831f39940b640dd877e0e1406e836706b238aa0b2c26d1d15048e6e6816500a104361da80c5818a064c0c78a3e818b294c0cc8abe815f1794091823504660c6420985711c3e0d742278ccf1dea00a40b581630969029e1d984ad096220ca046c7ef0036360422e828f0bfe203c3c3808d055216142ef80af0cae17cc0a28de51b0e3aa417680a70aa6156c18f831b0642373415d81cf00e6024c08680c505161dda057c853011b360422e828f0bfe133415482c7011a0c6c15d81df076e1b3c34d86d30cb208246b58dcd06420c7c17b858503960da432b84770a8e03140578d4f0ec503166a78790815f0a2c06280af0219072e2d0876f0f2e125425d821f1d060ea40578636811b360426685850b42361c0ef81450bd61b4c36886cf0cb21a4c34d8479011a1fb425d8033081220ca08ac235029a0baa080ccc71ea60baa053c2a9057a3d04630405f884a3c7c00840218afa179c053816b1afe008402f81150035017e00d8021039615f42f384a11e2e353c1478585076607ac41240218afa006c2f380a702d6017c1278021064a37d202fc22715a5008600d857d0bce029c080829d0bfe128478b8d4f051e16842ef807d00be074c0108257043a096414081e104550a060ec835d068e3bc403a804c845708ac43142598396313a115c8270ad62154421886f04561e7212bc01b0afa179c053816b0bfe128478b8d4f051e177c156825701f60a240e582590b060c643f781e105223d8435c869b10aa1b2c66241e19e2e353c0f0828e83a7177c2be801b014e040403e85e702c23aa40b3816b0bfe00a41c08e791b9a0c540e9803480bf094402f835084a3165c7b441e184e61fbc20285850dae183c41840a78036353c0f085ff04a2029c16181cb104d094600d8d4f03c23c5c0538d6b0586072c3ff87df0a8a207a0f0c28f00363c5c2be85e70942029c6b582c3039607842c281eb109a3c0c40641e18036029c161811583960452053c01b014e072c0f081150afa179c2508f17051e0ecc2c281eb8c1e214a0f0c01b014e072c6a78824822b17fc43a40a780360b042e981e10afa179c2508d4f051e16841d9832706360c9416b824f04a237440b1805f0502029c1488115080a0aaa053c01b0582174c2be83251ba20784128805f05ae0a7412780a700d234542e385df06ae32640f5845a853b006c396801b0afa179c0e3816b053a093a221cdcd02d911067408874887b06842f843ad8996113c7b1433f8ab617e464d420781b2081a0a9c6b708560cfc1a9815286d30e5420283ac84d30c9c190836884cb1ab432c85910b12087c18281dd0d0e145c1348265069214ac0578289063a16fa083c363020d031e0638b63019227ea21cc37706f630aa21bc55b0aa6036404941bf88d21082008c011037d017e008805e851b0044146442d8022144a214c0110f91109e0088526807f004401f43f380220fca01cc0110071107e008841e812b004404a44238022202a0fdc01103f510560088414881f00442d3440b8022147a0f9c01103e50d060088340867f004419f4409802238221eec0110a7504c60088130825b0044096433b80220cea1e4c01107910f5e008851c87a7004427943b9802213c21d5c01109d9054e00881528727004426e4381802212021a9c01108f50d46008846a868b004422f431980221142168c011086d0986008840882af00441c9407d80220d4a035c01106a100a6008802880d3004403e406780220c62032c73517c5012e39a8be6808f011c60f84d51835011e2688c16808b30641308b7880332d8c1c08b5c802f065c563401383062992008c3ab07720ecc009801108021d1436b828e80271c6c00882d10096011c009887108ad004e00981ab002e1ca40d084a70022100462d872907723a8c38140178022019403583d28027004c6a784c1002e3d7c1dc40178022104c009c4c100220f6c2978345002e006426181570bca181441b806700ca0114023806900d6004c122434580220b4426183b90bd20d1443c8d4f0c150d160088045008e14bc302834487a718146a7842285a313bc27182d087731d1c2ff874480230ee43a2879907560ecc1d585ff07ae1d1c2c2801107a61c841ca837f075a1cca008c49d00210f5e20283d39a9e1c5a1dcc6050e890eae3038744875332e4265439f874212340ae8f5c872305c475d81748707299c0c38183148104de595875f030605dc59e4107820e18241c14107820e3d6409b8e9d1b39041e6ce8e9d0852172c65c85db0b2e3b94038810707ea0fdc2a8835303ce024a083cd9d0b6e172c6ce8cb90b2e3b5c32983970aee0ffc07d8275020d0e0e6ce838f1972083c2ed85971dca34342338d9b082a01f41fa83f71966154405b82090a1d08ae1ca822a859f1af416742379ad608da1c0c4d309310a662088298837f139c07540df873e0d7478c81be8037006c3cc86050fa1006e2d08cc319d2182c00d87af01be1f2a00dc7d100361fba1bfc4ab0d3a11da00dc7d119be0dfc3e081470602195a00ac5e10622) (ReplayFast.packedGroup 6 0x6c1548d871936047477c825502920ccc2178da1009a3c6404880db01ca0c9c0ac8d6a81b7154c15381c101b61e9c0af83d4812305740b087a701c901362b2855b023a0fe40268e8b1c1e01cc1298091197502ce17b830f0c0617e42fb83b3026a06e400d8177045619cc34a86e50f7200cc0a2819f0166072a115c56d0cb20b8c770806483a32bbc51f89e9113a02020c8cd4d1bba07420c2c5d3056218d40144035849a00d41158c3682f305e40c28b2902f206140c88a5e83332d84579818117b9063630183b303320634231818d0962171c77785d90bea17dc60f82e91af22c8c0c081971712383c54b41998bb21f9a0c6c5d90395004e0cc8012831706ac0b7413b871e050403440f785661ce42d180f7027629740c687588277065c0c88ac881ef1ce415985a3031604ea048c5d31936361c69f80670aa603dc0b08333012103fe1f280fe844f12fc3e240218042089a12bc0211009093e0108fa0848b008441b400d8042003211fc0210e7d0896010874284330084439420d80421de20f6c0211055072e01088468373008440c419f8042216a0bec0210f8d05de01087f8826b00843d14125804221f2069c0210fa9034601084a4810f00842c0407b90c2021c0be807a810f27ac0bb89ee807f09847e3803f05de0e941d3805d856200a201ac37906f6067a012c0251146017401a8dcd02da05bc7328087130e034c06880ad044a0a54127832b041a381469a802301ea041c0f640d1804209dc1e08397079608641fa832b026a0d340e540259146017401a86631b9a05b40b7808701a638c43018119022e009403c812506ca22b40568e31007a0464702829f003a06e419540bf841a39a2030c0d10d1e19842068061052502760108e0b1646043c3f14081810202fc311809c847700842d0860a8443180c1d9421d8c2a36f47ae421780421d72032c02110ed012e0258065141608f44fe4065848609045ca404b97422f5c11f8a168033006402584d100c9030e18e835f018501561c48d4080130024291401780aa043400b8a5a840f16746534185830a05ec52842059be60f5a0f3c0210c1507260a08470811b05743aa408b89aa134c2d18c40810b079c014404b80962d8a03dc18313c100862ff802100f63a7c43a407b8c0e0ecc6a784b30042127410e807b0c0a1e642c28607076617fc139840505060ecc21e842680f73c34010c08b00420214180807a810b0084045808d010a353c7cf40858c0a1e6401085850116181c1d9856b080a0e541bf868b0d220ec46fc8f61040a0724042825d047637f20e4c39506fe15ac2c286a2804317fc30383b3011a0082045c5ff011a181c1d9808b0043206c42e80210ef6072441682510ff507262ff84a30881022e046808b0392353c41041c98392181c45883b2839320042518e811025022e30383b30caa18143cc8607076610142b585850bfe01ec010876f04421aac353808b0da614ac34586911ec2214c69d8339075e090416f87ec82772d245a085a3166d01ee0468808806309a430485b10b6e16f42d58d810c0a180403d813b0552179401c82171ad60aec70882071ba6082439e82450392129437683bd0782031c0184245842e3844300813b0c1201ec01c85b10b5609141e4848705a109166c082a9042e0aec104860100f60d4c2678258842f180409d860900f600e430282d706360b5420f8ef90949084e16b82d500d1072620c84ca81233a4c160407b855201ec17682ab02761794634824507b20f6c22b407b8b7a0aa41558553045208cc048807b042e0aa415580910aa608a4119807b046a01cc16a82bb1be60724014407b80f60e341c28e931ed902461558d87046608d418c8565042605240148091042d084e6c382a91b9e056463982130579072603481c904ae0762155c2d7055504c62f28131046a00a2155c1031ad504ee1c582a902760af40a082c10426085e20e8068827704ec17a4195842e192a062c0c5033606740ca8a32825f06740cd8a48824f04bc0938ab484fb30840cc8a8c83a334fc0e8424f84fa261c13f40c980560322108c161007100c6317807f14760fa41088031070503b612782c3056a35ac1558229058e171c17686f90fae070c0768d81058a3c7435a815905910b160478f19058a00a47ba83f4842318bc03f844b04210b2630582771b9a21fa162c08f1e323ea401442c384520b1c2e382ed05563c7435a8cbf058a05646e68ed500e234e4161887e858f0b1415587d70df2093c2f2801b1d52071c0e1811d01ee040c0b08159029a00a418c8335084e0b1c27783f4858f109c20a82f2858b08a478e82c505561ad40d5860a858b08a478e82ab0d6a05d4161c2770c150ad61148dff049e0ad42f642ab8df20c3c15542ad9a723c6423782f285573c146aa413982723b5214ec57107a1055e14e86090276055c1c382a306820a942da82a1065211a42d685b307ee333c3898f6303b2112422281f5074600441c8429d8c0a0a7409d816b02ae0e1c77a429d8c1211a40b088ae852315c47794047808e2ddc4328b7a851f3a2c0b8428193b627a40bf89f484b3177408e425788263bc2049c5910125039e0738de280bf178c02f41538ba6054a06fc0df18a9094617d8372804f009c128422b86da10e2107c563086d041e0838e0083e7367465c820f06c6041c2cb83ff04f2)))) (q (q (ReplayFast.packedGroup 6 0xca418f82a30c020c942de85ad0c1200347458571054a335c12b83f9000a1a340a1837c801b126c0b68e650776354c1d6805080030a8c15080070b7215c42de839d064a0a6c15280bb0c120ecc19480010842055c006816f063e01143008975068634fc198819303bd000614d82a5000e15c42de839d0176180419486090b5a0c9418f8001072e372407483f9075a1a340a1815f0245000600385710b7a0e7430083290c12109c2d6832505420a6c6f68eeb0002057c11b801a801b081423f4007801a0c7c0038d3f0bca16f4150829b054a0ca43b9801d0b5a16cc0fa8171029204c4015c35d08510076003831f001a182406884c3081d003618f80070c1200342f4829b054a0ca4015815102aa02ec6bc8050800f16f430483b3001a17a4150829b054a0c7c194800701123a2c00e82450042055c100401d8536001c74585bd0c120ecc1508329003a13d40ab8420803b1b0c0684007863e0ca401285bd0c120ecc15082a506520074068859109ea001c0b881570b6600da00ec60905420a6c152831f0652178c2d685b3025607d40108dcd00a10036006801d0bc6129c14d82a50b2216f42d980931c39007600684a7003900ae0688426803b1824150829b054a0ca41d980d109ea16f42d980830842024c0ab400d803a18242de802b06520a8406884f5063e0ecc15182a5000e055c33881b1079a00340d6403783c607d2015cc550b660a9414d85e3012616b418f8329005603ec0008487112d00ae0a7815105420c94300829b01521f4a003c2a10652193c003401d8c120072011ce6502e1007614d831f06520ecc2348601084e3e6c06885e30b7a007412282630491007600186c2801b008c0788591003a04f4261844f1c2204fc21487130019008e03c8c68803b1644078813d1c2204fc1fd86c30b7601f4006cd3f0129001e16e8170800b058c77980d0800700143b980d706560094003808f1cca03b406c80bd00e201cc03a8d3f00060b4c00e81e9042e008c5108b7b17be2c3c5e4811f03ee0032011c30706061d4200ec6eb039a326c2ad856507ea0524005c029051a0d7c19a8258800f06346b74005800a399400180251e323a2c69c80c7065601d4038800700162c3c5108b7b17be047c120800d03ee07f45e48209175500360158c1b16f600340d28d090c821914681806108060282006cc1b099a011c0068efb0b421434608400b83c20d0c30086630a2234c46b88881030227ac575800b15e9001e5838c0103022dc2002cdcd05a6063a001c0050082010c5e580031b9a3884556843317a50016001800504f20072002c0050006010c0038b4b182605ec01b8d35004603d40838e14806f014c0218007182600145a5817b1c62077405c80031b9a00dc6f38d63063203cc0838683057e01da01bc043006e304a0bdc0430006369c01bc17b1701001e00180071c0a369c08c8023003f12bc195400787d60f840018dcd00a600140038e311a961a0c00f802301e612bc70a82bf00ee2d1c6008ab117be2fc45d5823d006d01de0f586f0803f0fac1f08d4b0006358c69a811300ee07bc136832a803b074c05d801f003a0e8c0f881f30231074e039807103d2008c0894053800a000c663805301aa1c446b14053800a331c0018e650885001605880031f06001418682d2800b001400180b11f06014c1f8808f01e234fc146861480a7000c05880f11f06014c69f807c80a7000c00283f50b3e0b4a002c00301623e0c00280530082010c1f08f19179609d41738dcd04f234dc64d8ab318262fcc37d83071bc502c60f38c55000634dc1d081e70162315400181611e4e074c002804100860cac0b28bcb155a2d5c1f0844d179e092c5e941e7843a000a0eec6e703ba1bf417f870483bb1b9c18282f90e19074e001821d0006178c0208043084a315404782d312ea3d2c0d7827917a62d5c5e583e108a60d745e7801109aa1bd20e0c5530a9620d20c8c1f904062ef20c2c2af030905fe3988eb8819712ac26c40c181960f94060410f849e0eca07ec1590421036e13e8b0c81673aa40ed82b918c1027e0a880d0813712b4340409186e2317202dc0330512330409a817703da0c0c04883b30c063d3402d8125033e051404f40918b421334048819f19b60c3c0f34091998207b4202856b095a02441878c4d028a1a2434e86990d161a941d884db013606840c8832a8123133411d405b835609dc1354033841a00cc1458134806700cc2d0805b04ee079a02dc5a100b60244059832501b6399414740db803608e438780fd0359033e5a98ae302fe29ca059c05b006601345ee4091806616840d581e680b70c8418f8033062a0c6c02d8dcd1ad6006a02dcb611c1a0c6c01985a103ce138c270812100b62f8c578817f14f20fbc260843b0395016e01985a103ce13845f480330b42079c26680cf034a190c34b804d0ada11940bb810f15da08fc1128125188e016a026c78703a61e92019c091009a04d410f828b0166180c1d9856d02ee0be406d8595114e1a5471880330395036e09a804d02ee0be400d8587051602cc30183b3047215b42d080650e8207747708bbb0c260a9c38783290d7e11cc5aa85a909aa2f12048c04d026a02cc30183b30bb2175c3f3801b02ee01943a082f903ba093c5e2404d816606e471887e7026a0a2c05986030766178411c85a1031a) (q (ReplayFast.packedGroup 6 0x37400f4027989a01c4194804d02d2361c17482eb0aa63f1c08a804300f20cbc75981b50096085c0b3802d198e3e3c0e78739067a005c0d381a90b8e009c0ec83df19521b6c159806d0e7a02641f18377069a0c8c69686c5014602d412f407980e2331c08a8f8f05d615942ad83f905d6156c2b28cc7022a01c47c781cf05d2174c021833701023f1c2e381011952199c0b4816706521ce4026827b034e06a403c8efb064e13ac1f1845b06d604a417080c90766097c1654081877a0fe2038c2eb0aca156c2a982e90562174c08a8043198e31342f28025010202140b68e6500a2044c0888071066e0f1c0fa40859b0e3734028832d07f902060b8816f1cca048a034c1cd1d2e0caa026c069003a013203bcd81003501a600e8d810f52034a027c30702ed00ee0fe808080430e8476f84bd0c2a06ac0108cf30b8a174c25f84971d5e3b7c0a7814b074212f4205804500260ab42cf83d3009e025c01d84ef014a3e1c04280f91da201dc28180b8807712fc76f83a1097a06ac0108013055a167c02780b708160f4c04b8069045a02440a18325007609fa04bc2970381024603481030035013e0d58497074212fc435822680773b7c01084bf0356004c0b2840b036e125c33283a102963abc022814f0bc61334195817500920b6405f8e65130e00ec179848f04b637a4208839b18e208e40558199009e025c29681fd0f3e2eda010c6031e9a0c5418d8cf30b8a174c25f84971d5e3b7c0a783a1097a102c022859f07a600dc0af801b07720aec0e280770532008201bc423003500d6584818316e90056301819f006a00dc1d984ad000a06e40a384790d4233bc00a820d0f7205da00ac57f002900de1d9819f000a06e409a8223013605da01ac1ed033e05dc00281b905f600d409a86031ece0ecc0e58251006e075c1064035844602441104013802600d2059c231183d01fe087807e803f007c0b94087894e35a437640738ab6159403940838ab615941178073841e0fd2009c073002628fc0c38ad080db03dc0494017818a005a01cc4830071015e37684cb006b03540f240078036020c6c0822919360c7c0598209038e070c66082a9069e3b1400e8ea9029a3b8c03682db047208ec0d18321099a0fcc081815f0df203b427084e30182048402b80bb00ea021c1f78347006a1c943a6800680af1f5c01480e300d20d541fc40078a36015c3f880070fb1020e1548ea90452020c0af81a31ad5035618b87708173327405c408598f20d7c04240c396d220fc06140c781b604bc54c81971649030e5318ace80e7004c0c4819d1469019e01880011b0201cc12c874102a607140de400980ce002205ec11b099500162d08004800300043cc403180621e6205cc5a10a4902be2908798815b09943cc40a98b420b3a050cfab0f3102567b1879881270adc3cc408983761e62043c5a101dd020e7c2879880fb191c3cc40798b42169203bc5a10a5101ce2c7879880d714d43cc40678b5e1e62030c5930f3101762c8879880b715bc3cc4055882e1e62029c4130f31011e3008798808b18243cc40218b42021a00fced51e62041200ec6010009003e1ae845a800b003c0028134801f0c3c30185e50f320b9c6c0822f19623bbc2e982b1022a010c00783291cfa0c9c0ac815d1ac6056c1f783e507da25dc09983370fce011c01a83b30e920bf420d8bf517d230cc515812707cd003e777830f022a010c15885d3196208bc6c082e70b3a180c00285e90bca00741f683ef12ee04cc19b87e71e8e011c004800f00a6021c0d983c507ca04541588d3f008a04e400f802080a7042c14a87890655003e08a82b100120cb41f783e5006a054469f82db0af201ac28380ad008a0ecc068813909521454007867103fe0cac090820b03260c2c10b865104862c6c5d740478a02015200ec30f022a3bbc2ce822f061e0a1c00e820b00860ac42e98d3f00fa07ec1af800901860cdc2808e9480870abc02e400f83aa28aa002c005064a0c3c12d818d003604741548f971aba019c64d82bb1be610bc15383330aa62e9400740418a9e10d2010c33b03261fca002c799000a096c02d4005861e010400280e502f234dc19540058082096c02184df02a2180c020825b1cca010c26f818d1ade00140a48d3900e204140228e310bca008462880ff066603aa022c3ed07de05240a685e50ba60abc172802902ea008409983c5066d010e7188117023201c4388404184b6010406a8772808301040e78738808306bc0ae8a7b15e6065c5ee40058c06063408e82a91f2e0cfc1878d8719360d142fe81490c2a154c199826901ca0f9400281988013171c0044037896e0b32009c19b002500761898206801b086c09d40078cee0bc2000c001001a0584003849b0c12180418f8329003a132c012401d803a0004006816b0c120ecc2d685bd000e15c414d803702560a442e085cb01060dd42824037803a00040068161063e0ca4028401d9b9a00360038001093618242dc85ad0c0215c414d82a5063e0ca400685e51a7e0eac3b980fb046a00740b682e9078e06142848cd7015e132a00ec00d0bca16b40038571063e34fc1d580fb046a000414d82a50ee616f40b18149053a00a41978f62801b001c000849b0c120ecc2d685bd0c0215c414d831f06520034745801d012a15841d68082803b0a6c00380010936) (ReplayFast.packedGroup 5 0x171c2e2839f014e0c9c15e816702b20c841b74005803e180c1d98005001f12c40e54005802a007c3f3801b0c0600f4002810f01c1001600b8015003e1f9c00d8603007a0c6c6f98311000a043c03f8f191f02003c61a4017803e006c01e80150b36180c33180251ade004c2e385c5003200a40078e0b1ed6121c0548161057a0b04334802b002e0332015c3251e3231c40bf4029803e006c01e80150c061f9c0538027821e02ca00ac4c70029007e00a84c51c62176418880df00be006a00ec0d108f205141354019832a373a00bc06f006900460008894801f10040078f25098e382c2e2849b002d003e26384010032003c2eb85e31e3e0e847c4835f0022006a00cc047001e3cbc3f384c70cc6175c200859b1c3a006473d8d61063e0c6c1d98dbd04de04dc0908e65080a101c1e7801d00f602c412083c2803b1014258881c80333cbc2eb8485002f131c1d98e7b037d003e00d8047098e003c7ce80190bb20ecc3f38615002d006602384c70802003c1d08f1f1f12397c2f1801101d607647a387e70766005e202881d0962118c04e400f8802131c02383a11f121714212842b1e161f9c731831f0766101473d881d08620064258808b1711002e1908009803e0074004823b0001002600f8017003a008c00780091b02326c6e780310ab608cc11a8851065634dc00581510292015c0158028801705246c08c9b046a02ec03a832b0062024c119855b1b9e0aa4026801d0052009c29e802d001601ca016c5e507de054426580bd06320e6404f86710765009e2b2855b19720d7c0e4808300723dea004c00f0046005c013808f1a7e0cac1968d39045e3ae465f806103f638541588008804f008c044800f000e007c00b804d003a179469f832b00d234dc067801301ca030c01781fd047a085c08a81510292015c02e802906c20d740ec842901ba31c4060828103a20104149803b0212197c6e28a86801f008c003801f002e06bc69f814902ba069c134800f08c21b6c01380c7088e017417a8428804f05440ad81a1009a0074707822f1d72323c025817d0eb6032c3ab400f9a7e045400b8149005209a40ae8151000e056c0d7801f009a00740138e0f045e3ae465f8c8f0b8e174c025800f010e0ecc6eb8f28804f34fc08a8017029205640ae8151064e06bc011801f009a007404480c700ba132c1b081f1155e2fbc0c8819301ce2c32011c01d0476007e00380770066011200bc01704ee005c013801f198e06ac0114027802e37340c5401f802e013408684e500a1005e6c38fc7189a00742f28cc7022a0ba417580430562156c03881a71f1e073c00b8027007e132c0ec835d0852))) (q (ReplayFast.packedGroup 4 0x2400183b3003e00f400584690396043c6ab8c1d0342120c13840098012005c0018001076600341958da70db60044007810f06b5004600b8001001a0cac00880030db6369c1d9800f021e2a5c60f81971645004604680030db600ac0478036801b005c0018001064e004c00882850fd2050400680590b6a01f2009ce050025004600880030059004619380031c0a009a001c0030035002e02780188007005c00c800b00020ecc02e8f111e4a31547978c571e4e130c326814f0296058425980030022018c0ec80230092108c123831b1105004600b800b09863cbc7888f270c9a00641d984b30006016c008812d002e000401a832b015e02dc1094003802e00043c380250e82000c5ef8c0114422f242488a8e801700640bb8031033e005c003800b00ee0ecc259804f005e1b3c34d86d30cae00740a28de5026a08340298f09015a0192018c031076500d600b80011b9d00ce00c80318506067c32b8147037100be00c8d9902ed008601081da8023005c02d805d00aa01ac008402387263152010c31b0011007623a801c802f006401181b9002e3c0c010819e805b003c1d94005800a019a015c00501f900a60028426804b001418a401f800a132a00cc0050249005e002823a802b002418d8d6a800b011c00d8015003e180c01e80051cf6) (q (ReplayFast.packedGroup 2 0x6c0048321000600a423482f700020ecc00c810f0bde1b5430884d70802002c0038021002a374c0b08de501c21a7c00f8093000a0852005c01700060ecc087800905ee00642f786d50c22135c20086d10d260c8401481cb087e0d2400585e30432095c04a805b0142099c012400b80660eca004c0190036) (ReplayFast.packedGroup 0 0x17008a000c1d9800f002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19932 : (runProg 6 (evenMask 217) (s19932,get4 s19932 0) p19932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h58 h64 h78 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have good : Claims4 f s19932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5529 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),Z6800,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z7738 u94 94),Z2030,Z2030⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u1 Z176 1),Z5958,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,Z6986,Z1178,Z1178⟩,Z2322,Z3620⟩,⟨⟨(R u78 Z472 78),Z6246,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1569 15),Z7245,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2598,(R Z4355 u91 91)⟩,⟨⟨(R u15 Z711 15),Z6522,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1853 68),Z7471,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2805,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5684 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z6853,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2072,(R Z7791 u46 46),Z2072,Z2072⟩,Z3359⟩,⟨⟨(R Z254 u14 14),Z6020,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1223 96),Z7044,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u78 Z2390 78),Z3741⟩,⟨⟨(R u4 Z554 4),Z6298,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7283 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2659,(R (R Z4640 u60 60) u124 124)⟩,⟨⟨Z758,Z6590,Z758,Z758⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7522 u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z2859,Z5309⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5804 u50 50) u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z6909,Z1090,Z1090⟩,⟨(R (R Z2212 u41 41) u59 59),Z7846,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3470⟩,⟨⟨(R u4 Z339 4),Z6092,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7182,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u103 Z2432 103),Z3854⟩,⟨⟨(R u68 Z592 68),Z6354,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1761,Z7364,Z1761,Z1761⟩,(R Z2718 u124 124),(R (R (R Z4722 u60 60) u62 62) u124 124)⟩,⟨⟨(R Z885 u26 26),Z6664,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1965,(R Z7584 u46 46),Z1965,Z1965⟩,(R u121 Z2935 121),(R (R (R Z5394 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5840 u50 50) u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z6935,Z1135,Z1135⟩,Z2242,Z3548⟩,⟨⟨(R u68 Z379 68),Z6174,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1473 u25 25) u61 61),Z7204,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,(R u128 Z2486 128),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u78 Z685 78),Z6442,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1805,(R Z7430 u46 46),Z1805,Z1805⟩,(R u117 Z2749 117),Z5114⟩,⟨⟨Z940,Z6748,Z940,Z940⟩,⟨(R u103 Z2010 103),Z7667,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z5451 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5563 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z6814 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2052 u39 39),(R (R Z7759 u46 46) u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u65 Z206 65),Z5974,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z7003,Z1182,Z1182⟩,Z2334,Z3651⟩,⟨⟨(R u15 Z499 15),Z6260,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u15 Z1573 15),Z7259,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2607 u122 122),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R u15 Z715 15),(R Z6538 u94 94),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1860 68),Z7480,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53),Z5228⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5702 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z6870 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2125 121),(R Z7819 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R u78 Z269 78),Z6038,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1268 121),(R Z7078 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2402,Z3763⟩,⟨⟨(R u4 Z561 4),Z6314,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7295,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2665,(R Z4668 u62 62)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6610,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1924,Z7534,Z1924,Z1924⟩,(R Z2883 u64 64),(R (R (R (R Z5324 u26 26) u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5815 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z6913 u46 46),Z1114,Z1114⟩,Z2221,Z3489⟩,⟨⟨(R u4 Z346 4),Z6118,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1349,Z7186,Z1349,Z1349⟩,(R u103 Z2444 103),Z3875⟩,⟨⟨(R u78 Z631 78),Z6378,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1765,Z7368,Z1765,Z1765⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z4732 u62 62)⟩,⟨⟨Z905,Z6678,Z905,Z905⟩,⟨Z1969,Z7602,Z1969,Z1969⟩,(R u121 Z2939 121),(R Z5402 u26 26)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5850 u60 60) u62 62) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z6940,Z1155,Z1155⟩,(R (R Z2289 u106 106) u124 124),Z3582⟩,⟨⟨(R u1 Z392 1),Z6206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u94 94),(R Z7223 u46 46),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2493,Z4199⟩,⟨⟨(R u78 Z693 78),Z6470,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1822 4),(R Z7444 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2753,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R Z964 u91 91),Z6755,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2014 103),(R Z7678 u46 46),(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z3211,(R (R (R Z5478 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5571,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z6824,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2058 103),Z7773,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3337⟩,⟨⟨(R u65 Z213 65),(R Z5990 u94 94),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),Z7007,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2345,Z3696⟩,⟨⟨Z517,Z6272,Z517,Z517⟩,⟨(R u96 Z1588 96),Z7263,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2613,Z4488⟩,⟨⟨(R u15 Z719 15),(R Z6558 u94 94),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1865,Z7492,Z1865,Z1865⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5790 u50 50),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z6879 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u42 Z2151 42),(R Z7827 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3413⟩,⟨⟨(R u15 Z289 15),Z6054,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1280 121),Z7142,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u15 Z2408 15),Z3806⟩,⟨⟨(R u68 Z574 68),Z6326,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),Z7302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2693,(R (R (R Z4682 u50 50) u60 60) u124 124)⟩,⟨⟨(R u65 Z840 65),Z6630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),(R Z7557 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u128 Z2899 128),(R (R Z5338 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5822,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1124 u94 94),Z6920,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2234,Z3498⟩,⟨⟨(R u4 Z353 4),Z6134,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z7193,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,Z2461,Z3883⟩,⟨⟨(R u78 Z635 78),Z6402,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1788 u39 39),Z7399,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2740 117),Z5072⟩,⟨⟨Z914,(R Z6692 u46 46),Z914,Z914⟩,⟨Z1973,(R Z7623 u46 46),Z1973,Z1973⟩,(R u121 Z2943 121),(R (R (R (R Z5415 u26 26) u60 60) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5857 u50 50) u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,Z6944,Z1165,Z1165⟩,(R Z2293 u124 124),Z3591⟩,⟨⟨(R u65 Z424 65),(R Z6218 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z7232,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,Z2498,(R (R Z4255 u26 26) u91 91)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z6484,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1831 4),(R Z7450 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2782 117),Z5171⟩,⟨⟨(R Z969 u91 91),Z6779,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2022 103),Z7702,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z3235 u61 61) u64 64),(R Z5493 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5584 u60 60) u62 62) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z6842 u94 94),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2064 103),(R Z7783 u46 46),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3352⟩,⟨⟨Z225,Z6006,Z225,Z225⟩,⟨(R u96 Z1216 96),(R Z7031 u46 46),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2382,Z3733⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6282,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1638 96),(R Z7274 u46 46),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R Z2639 u49 49) u59 59),(R Z4508 u62 62)⟩,⟨⟨(R u15 Z723 15),Z6578,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 Z1903 117),Z7509,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2845 117),(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5796 u50 50),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z6905,Z1076,Z1076⟩,⟨Z2196,(R Z7837 u46 46),Z2196,Z2196⟩,Z3422⟩,⟨⟨(R u103 Z323 103),Z6074,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1328,Z7173,Z1328,Z1328⟩,(R u15 Z2417 15),Z3827⟩,⟨⟨(R u68 Z586 68),Z6338,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,Z7340,Z1712,Z1712⟩,(R Z2714 u124 124),(R Z4704 u62 62)⟩,⟨⟨(R u65 Z851 65),Z6656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z7567,Z1957,Z1957⟩,(R u128 Z2903 128),(R Z5383 u26 26)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5832 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),(R Z6928 u46 46),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2238,Z3540⟩,⟨⟨(R u68 Z367 68),Z6150,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7197,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R (R Z2477 u46 46) u64 64),(R Z4127 u26 26)⟩,⟨⟨(R u78 Z679 78),Z6422,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u103 Z1796 103),(R Z7424 u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2744 117),(R (R Z5082 u26 26) u50 50)⟩,⟨⟨Z924,Z6719,Z924,Z924⟩,⟨(R u103 Z2004 103),(R (R Z7648 u46 46) u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z3037 121),(R (R (R Z5428 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5869 u60 60) u62 62) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1172,Z6976,Z1172,Z1172⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3602⟩,⟨⟨(R u65 Z431 65),Z6234,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,Z7239,Z1564,Z1564⟩,(R u121 (R u117 Z2538 117) 121),(R (R Z4308 u26 26) u62 62)⟩,⟨⟨(R u15 Z707 15),Z6502,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1837 4),(R Z7457 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2786 117),(R (R (R Z5190 u60 60) u62 62) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z6789 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2026 103),(R Z7727 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u128 Z3246 128),(R (R (R (R Z5506 u60 60) u62 62) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5531,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z6801,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2042,(R Z7754 u94 94),Z2042,Z2042⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u1 Z180 1),Z5962,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,Z6989,Z1179,Z1179⟩,Z2325,Z3642⟩,⟨⟨(R u78 Z478 78),Z6250,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u15 Z1570 15),Z7246,(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2599,(R (R Z4364 u62 62) u91 91)⟩,⟨⟨(R u15 Z712 15),Z6524,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1854 68),(R Z7475 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2806,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5690 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z6857,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2082,Z7797,Z2082,Z2082⟩,Z3373⟩,⟨⟨(R u78 Z262 78),Z6022,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1226 96),Z7048,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u78 Z2394 78),Z3756⟩,⟨⟨(R u4 Z555 4),Z6302,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1649 96),Z7284,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2660,(R Z4651 u50 50)⟩,⟨⟨(R u15 Z767 15),Z6592,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7525 u94 94),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2878,(R (R (R Z5310 u60 60) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5806 u50 50),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z6910,Z1093,Z1093⟩,⟨(R (R Z2215 u41 41) u59 59),(R Z7849 u46 46),(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,Z3471⟩,⟨⟨(R u4 Z340 4),Z6094,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7183,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u103 Z2438 103),Z3861⟩,⟨⟨Z595,Z6358,Z595,Z595⟩,⟨(R Z1762 u106 106),Z7365,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2724 53),(R (R (R Z4723 u60 60) u62 62) u124 124)⟩,⟨⟨Z895,Z6666,Z895,Z895⟩,⟨Z1966,Z7586,Z1966,Z1966⟩,(R u121 Z2936 121),(R Z5396 u26 26)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5842 u50 50),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R Z6936 u94 94),Z1137,Z1137⟩,(R u42 Z2243 42),Z3550⟩,⟨⟨Z384,Z6182,Z384,Z384⟩,⟨Z1487,Z7206,Z1487,Z1487⟩,(R u128 Z2488 128),(R Z4183 u62 62)⟩,⟨⟨(R u78 Z687 78),Z6450,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z1808 103),Z7431,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2750 117),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨Z941,Z6749,Z941,Z941⟩,⟨(R u103 Z2011 103),Z7673,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5452 u62 62) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5565,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z6820,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2053 u39 39),(R Z7760 u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u65 Z207 65),Z5978,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,Z7004,Z1186,Z1186⟩,Z2336,Z3675⟩,⟨⟨(R u15 Z500 15),Z6262,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1575 u32 32),Z7260,(R Z1575 u32 32),(R Z1575 u32 32)⟩,(R Z2608 u122 122),(R Z4416 u62 62)⟩,⟨⟨(R u15 Z716 15),(R Z6546 u94 94),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1862 68),(R Z7483 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2819 53),Z5231⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5705 u60 60) u62 62) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z6874 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2126 121),Z7821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨(R u78 Z274 78),Z6042,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1270 121),Z7087,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2404,Z3787⟩,⟨⟨(R u4 Z563 4),Z6316,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z7296,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2666,(R Z4674 u50 50)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z6614 u46 46),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1937,Z7536,Z1937,Z1937⟩,(R u128 Z2893 128),(R (R Z5326 u26 26) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5816 u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,Z6914,Z1115,Z1115⟩,Z2222,Z3491⟩,⟨⟨(R u4 Z347 4),Z6122,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1358,Z7190,Z1358,Z1358⟩,(R Z2450 u79 79),Z3880⟩,⟨⟨(R u78 Z632 78),Z6382,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1773,Z7380,Z1773,Z1773⟩,(R u117 Z2737 117),(R Z5058 u91 91)⟩,⟨⟨Z908,Z6680,Z908,Z908⟩,⟨Z1970,Z7615,Z1970,Z1970⟩,(R u121 Z2940 121),(R (R (R (R Z5405 u26 26) u50 50) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5851 u60 60) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z6941,Z1158,Z1158⟩,(R Z2290 u106 106),Z3583⟩,⟨⟨(R u65 Z415 65),Z6210,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u94 94),Z7224,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u128 Z2494 128),Z4228⟩,⟨⟨(R u78 Z696 78),Z6474,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1825 4),(R Z7447 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2756 53),Z5164⟩,⟨⟨Z966,Z6761,Z966,Z966⟩,⟨(R u103 Z2016 103),Z7679,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z5480 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5574 u50 50) u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z6825 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2059 103),Z7779,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3339⟩,⟨⟨(R u65 Z214 65),Z5994,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z7023 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2346,Z3719⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6274,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1594,Z7269,Z1594,Z1594⟩,Z2623,(R Z4491 u50 50)⟩,⟨⟨(R u15 Z720 15),(R Z6560 u94 94),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1871,Z7501,Z1871,Z1871⟩,(R u117 Z2836 117),Z5257⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5793 u60 60) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z6901,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u58 (R u42 Z2152 42) 58),(R Z7833 u46 46),(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,Z3415⟩,⟨⟨(R u15 Z295 15),Z6058,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1282 u91 91),Z7155,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u15 Z2411 15),Z3808⟩,⟨⟨(R u68 Z577 68),Z6330,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1694 65),(R Z7303 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2695,(R (R (R Z4684 u50 50) u60 60) u124 124)⟩,⟨⟨(R u65 Z843 65),Z6634,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1950 u46 46),Z7558,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u128 Z2900 128),(R Z5339 u26 26)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5825 u50 50) u60 60) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,Z6923,Z1125,Z1125⟩,Z2235,Z3501⟩,⟨⟨(R u68 Z361 68),Z6138,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z7194,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,Z2463,Z3884⟩,⟨⟨Z644,Z6406,Z644,Z644⟩,⟨(R Z1790 u39 39),Z7402,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u117 Z2741 117),(R Z5076 u26 26)⟩,⟨⟨Z915,Z6702,Z915,Z915⟩,⟨Z1974,Z7624,Z1974,Z1974⟩,(R u121 Z2944 121),(R (R (R Z5416 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z5860 u50 50) u60 60) u62 62) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1166,Z6950,Z1166,Z1166⟩,(R (R Z2294 u106 106) u124 124),Z3594⟩,⟨⟨(R u65 Z427 65),Z6222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z7234 u46 46),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,(R u128 Z2499 128),(R Z4277 u26 26)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z6486,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1833 4),(R Z7451 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2783 117),(R (R Z5175 u60 60) u124 124)⟩,⟨⟨Z970,Z6781,Z970,Z970⟩,⟨(R u103 Z2023 103),Z7715,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3237 u59 59) u61 61),(R (R (R (R Z5496 u50 50) u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5585 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z6845 u94 94),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2065 103),Z7784,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3353⟩,⟨⟨Z228,Z6010,Z228,Z228⟩,⟨(R u96 Z1217 96),Z7034,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u78 Z2383 78),Z3735⟩,⟨⟨Z546,Z6284,Z546,Z546⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7275,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2646,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u15 Z724 15),Z6580,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u117 Z1905 117),Z7510,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 (R u103 Z2846 103) 117),Z5297⟩⟩,⟨⟨⟨Z88,(R (R Z5799 u60 60) u124 124),Z88,Z88⟩,⟨Z1079,Z6906,Z1079,Z1079⟩,⟨Z2198,(R Z7838 u46 46),Z2198,Z2198⟩,Z3424⟩,⟨⟨(R Z328 u79 79),Z6078,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7176,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u15 Z2420 15),Z3829⟩,⟨⟨(R u68 Z587 68),Z6340,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1744,Z7344,Z1744,Z1744⟩,Z2715,(R (R Z4712 u60 60) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z6658 u46 46),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,Z7569,Z1959,Z1959⟩,Z2904,(R (R (R Z5387 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5835 u60 60) u62 62) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,Z6929,Z1129,Z1129⟩,Z2239,Z3543⟩,⟨⟨(R u68 Z372 68),Z6160,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1447,(R Z7198 u46 46),Z1447,Z1447⟩,(R (R Z2478 u46 46) u64 64),Z4143⟩,⟨⟨(R u78 Z680 78),Z6426,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z1797 103),Z7425,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u117 Z2745 117),(R Z5087 u26 26)⟩,⟨⟨Z930,Z6722,Z930,Z930⟩,⟨(R u103 Z2005 103),(R Z7649 u94 94),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u121 Z3039 121),(R (R Z5429 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5870 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1175,(R Z6978 u46 46),Z1175,Z1175⟩,(R (R Z2319 u46 46) u61 61),Z3603⟩,⟨⟨Z436,Z6236,Z436,Z436⟩,⟨(R u15 Z1565 15),Z7242,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4311 u26 26)⟩,⟨⟨(R u15 Z708 15),Z6510,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1838 4),Z7458,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2787 117),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨(R u4 Z980 4),Z6790,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2027 103),(R Z7728 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u128 Z3247 128),(R (R (R Z5507 u60 60) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5556 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z6803,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2044,(R (R Z7755 u46 46) u94 94),Z2044,Z2044⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u1 Z181 1),Z5966,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1180,(R Z6992 u94 94),Z1180,Z1180⟩,Z2328,Z3644⟩,⟨⟨(R Z490 u106 106),(R Z6254 u94 94),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1571,(R Z7248 u94 94),Z1571,Z1571⟩,Z2602,(R Z4367 u91 91)⟩,⟨⟨(R u15 Z713 15),Z6526,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1857 68),Z7476,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2808 53),(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5695 u50 50) u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z6861,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2121 121),(R Z7812 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨(R u78 Z263 78),Z6030,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1228 96),Z7071,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2395 u106 106),Z3758⟩,⟨⟨(R u4 Z557 4),Z6306,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7287 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2661,(R (R Z4662 u60 60) u124 124)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6602,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u117 Z1914 117),(R Z7528 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2880 u64 64),(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5808 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,Z6911,Z1099,Z1099⟩,Z2216,Z3472⟩,⟨⟨(R u4 Z341 4),Z6102,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1346,(R Z7184 u46 46),Z1346,Z1346⟩,Z2439,Z3866⟩,⟨⟨Z599,(R Z6362 u94 94),Z599,Z599⟩,⟨(R Z1763 u106 106),(R Z7366 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2729 53),(R (R (R Z4724 u60 60) u62 62) u124 124)⟩,⟨⟨Z899,(R Z6674 u46 46),Z899,Z899⟩,⟨Z1967,Z7600,Z1967,Z1967⟩,(R u121 Z2937 121),(R (R (R Z5400 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5844 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,Z6937,Z1151,Z1151⟩,(R Z2267 u60 60),Z3551⟩,⟨⟨Z387,Z6186,Z387,Z387⟩,⟨Z1490,Z7212,Z1490,Z1490⟩,(R u128 Z2490 128),(R Z4184 u62 62)⟩,⟨⟨(R u78 Z689 78),(R Z6454 u94 94),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1815,Z7439,Z1815,Z1815⟩,(R u117 Z2751 117),Z5157⟩,⟨⟨Z944,Z6750,Z944,Z944⟩,⟨(R u103 Z2012 103),(R Z7674 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5453 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5566 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z6821,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2055 u39 39),(R (R Z7763 u46 46) u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3317⟩,⟨⟨(R u65 Z208 65),Z5982,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R Z7005 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2342,Z3691⟩,⟨⟨(R u15 Z506 15),Z6266,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1581 96),(R Z7261 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2610 u122 122),Z4419⟩,⟨⟨(R u15 Z717 15),(R Z6550 u94 94),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1863 68),(R Z7484 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2821 53),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5706 u60 60) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z6875,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2128 121),Z7824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z277,Z6046,Z277,Z277⟩,⟨(R u121 Z1271 121),Z7104,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u15 Z2405 15),Z3789⟩,⟨⟨(R u4 Z564 4),Z6318,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),Z7298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2673,(R Z4676 u50 50)⟩,⟨⟨Z811,Z6618,Z811,Z811⟩,⟨(R Z1945 u46 46),Z7552,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u128 Z2894 128),(R (R Z5334 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z5817 u50 50),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1118,Z6915,Z1118,Z1118⟩,Z2224,Z3493⟩,⟨⟨(R u4 Z351 4),Z6126,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1367 u25 25) u59 59),Z7191,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,Z2454,Z3881⟩,⟨⟨(R u78 Z633 78),Z6390,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1779,Z7389,Z1779,Z1779⟩,(R u117 Z2738 117),Z5059⟩,⟨⟨Z911,Z6682,Z911,Z911⟩,⟨Z1971,(R Z7619 u46 46),Z1971,Z1971⟩,(R u121 Z2941 121),(R (R (R Z5409 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5854 u50 50) u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R Z6942 u46 46),Z1161,Z1161⟩,(R (R Z2291 u106 106) u124 124),Z3585⟩,⟨⟨(R u65 Z418 65),Z6212,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u94 94),Z7227,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2495,(R Z4248 u62 62)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z6478 u46 46),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1827 4),(R Z7448 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2757 53),Z5165⟩,⟨⟨(R Z967 u91 91),Z6764,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2018 103),(R Z7682 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z5485 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5578 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z6826,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2061 103),Z7780,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3341⟩,⟨⟨(R u65 Z218 65),Z5998,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R Z7027 u46 46),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2347,Z3721⟩,⟨⟨(R Z543 u91 91),Z6276,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7272,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R (R Z2634 u49 49) u59 59),Z4499⟩,⟨⟨(R u15 Z721 15),(R Z6562 u94 94),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u53 Z1879 53),Z7503,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2843 117),(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5794 u62 62),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z6902,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2189,Z7834,Z2189,Z2189⟩,Z3417⟩,⟨⟨(R Z304 u39 39),(R Z6062 u94 94),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1316,(R Z7163 u46 46),Z1316,Z1316⟩,Z2413,Z3823⟩,⟨⟨(R u68 Z580 68),(R Z6334 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),Z7304,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2704,(R (R Z4688 u50 50) u62 62)⟩,⟨⟨(R u65 Z845 65),Z6646,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z7562 u46 46),Z1954,Z1954⟩,Z2901,(R (R (R Z5360 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5827 u50 50),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1126 u94 94),Z6926,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2236,Z3505⟩,⟨⟨(R u68 Z365 68),Z6146,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1431 96),Z7195,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2472,Z3885⟩,⟨⟨Z645,(R Z6410 u94 94),Z645,Z645⟩,⟨(R u103 Z1792 103),Z7414,(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u117 Z2742 117),(R Z5079 u26 26)⟩,⟨⟨Z916,Z6716,Z916,Z916⟩,⟨Z1975,Z7641,Z1975,Z1975⟩,(R (R u121 Z2945 121) u122 122),(R (R Z5417 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5861 u50 50) u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1167,Z6962,Z1167,Z1167⟩,Z2295,Z3596⟩,⟨⟨(R u65 Z428 65),Z6224,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1526 u14 14) u26 26) u32 32) u62 62),Z7235,(R (R (R (R Z1526 u14 14) u26 26) u32 32) u62 62),(R (R (R (R Z1526 u14 14) u26 26) u32 32) u62 62)⟩,(R u128 Z2500 128),(R Z4287 u26 26)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z6494 u94 94),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1834 4),Z7455,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2784 117),Z5177⟩,⟨⟨(R u4 Z973 4),Z6784,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2024 103),(R Z7723 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u128 Z3243 128),(R (R (R Z5503 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5677 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z6850,Z1023,Z1023⟩,⟨(R u103 Z2066 103),(R Z7787 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z3355⟩,⟨⟨(R Z249 u14 14),(R Z6014 u46 46),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1219 96),Z7038,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u78 Z2384 78),Z3738⟩,⟨⟨(R u4 Z548 4),Z6286,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1640 96),(R Z7279 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2649,(R Z4616 u62 62)⟩,⟨⟨(R u15 Z725 15),Z6582,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u117 Z1907 117),(R Z7518 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2847 117),(R Z5302 u50 50)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z6907 u94 94),Z1087,Z1087⟩,⟨Z2207,(R Z7843 u46 46),Z2207,Z2207⟩,Z3430⟩,⟨⟨Z334,Z6082,Z334,Z334⟩,⟨(R (R Z1337 u94 94) u122 122),Z7177,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2428,Z3830⟩,⟨⟨(R u68 Z589 68),Z6342,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1750,Z7350,Z1750,Z1750⟩,(R Z2716 u124 124),Z4719⟩,⟨⟨Z859,(R Z6660 u46 46),Z859,Z859⟩,⟨Z1961,(R Z7574 u46 46),Z1961,Z1961⟩,(R u128 Z2905 128),(R Z5389 u26 26)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5836 u60 60) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1131,Z6930,Z1131,Z1131⟩,Z2240,Z3546⟩,⟨⟨(R u68 Z373 68),Z6162,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1450,Z7199,Z1450,Z1450⟩,Z2484,(R Z4167 u50 50)⟩,⟨⟨(R u78 Z682 78),Z6430,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z1802 103),Z7428,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2747 117),(R (R Z5100 u62 62) u91 91)⟩,⟨⟨Z935,Z6728,Z935,Z935⟩,⟨(R u103 Z2007 103),(R Z7656 u46 46),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R Z3050 u91 91) u124 124),(R Z5430 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5872 u60 60) u62 62) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,Z6979,Z1176,Z1176⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z3606⟩,⟨⟨Z440,Z6238,Z440,Z440⟩,⟨Z1566,Z7243,Z1566,Z1566⟩,(R u121 (R u117 Z2550 117) 121),(R Z4315 u91 91)⟩,⟨⟨(R u15 Z709 15),Z6512,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1848 68),Z7459,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2788 117),(R (R Z5193 u26 26) u91 91)⟩,⟨⟨(R u4 Z982 4),Z6797,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2028 103),(R Z7735 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3263,(R (R Z5508 u62 62) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5558,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z6809,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2047,(R Z7756 u94 94),Z2047,Z2047⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u65 Z202 65),Z5970,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,Z7002,Z1181,Z1181⟩,Z2330,Z3649⟩,⟨⟨Z493,Z6258,Z493,Z493⟩,⟨(R u15 Z1572 15),(R Z7254 u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2605,Z4376⟩,⟨⟨(R u15 Z714 15),(R Z6534 u94 94),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1859 68),(R Z7479 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2810 53),(R (R (R Z5219 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5697 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z6865 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2123 121),Z7818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨(R u78 Z268 78),Z6034,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1231,Z7077,Z1231,Z1231⟩,Z2401,Z3762⟩,⟨⟨(R u4 Z560 4),(R Z6310 u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7290,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2662,(R (R Z4664 u60 60) u124 124)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6606,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 Z1917 117),Z7533,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2881 u64 64),(R (R (R Z5321 u26 26) u50 50) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5814 u60 60) u62 62) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z6912,Z1103,Z1103⟩,Z2220,Z3488⟩,⟨⟨(R u4 Z345 4),Z6110,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1347,Z7185,Z1347,Z1347⟩,(R u103 Z2441 103),Z3868⟩,⟨⟨(R u15 Z615 15),Z6370,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1764 u106 106),Z7367,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2735 53),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z901,(R Z6676 u46 46),Z901,Z901⟩,⟨Z1968,(R Z7601 u46 46),Z1968,Z1968⟩,(R u121 Z2938 121),(R (R Z5401 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5847 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1153,Z6938,Z1153,Z1153⟩,Z2275,Z3574⟩,⟨⟨(R u1 Z389 1),Z6202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u94 94),Z7220,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2491,(R Z4195 u91 91)⟩,⟨⟨(R u78 Z691 78),Z6462,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1818,Z7441,Z1818,Z1818⟩,(R u117 Z2752 117),Z5158⟩,⟨⟨Z956,Z6753,Z956,Z956⟩,⟨(R u103 Z2013 103),Z7675,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z3209 u94 94) u122 122),(R Z5476 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5569 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z6823,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2056,(R (R Z7764 u46 46) u94 94),Z2056,Z2056⟩,Z3331⟩,⟨⟨(R u65 Z212 65),Z5986,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,Z7006,Z1205,Z1205⟩,Z2344,Z3692⟩,⟨⟨(R u15 Z512 15),Z6270,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1583 96),Z7262,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R Z2611 u122 122),Z4480⟩,⟨⟨(R u15 Z718 15),(R Z6552 u94 94),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1864 68),Z7486,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2833 117),(R Z5233 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z6878 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2131 u106 106),Z7825,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3412⟩,⟨⟨Z281,Z6050,Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z7141 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2407,Z3800⟩,⟨⟨(R u4 Z566 4),Z6322,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),Z7301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2692 u50 50) u60 60),(R Z4679 u50 50)⟩,⟨⟨(R u1 Z814 1),Z6622,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1946 u46 46),(R Z7553 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u128 Z2896 128),(R (R (R Z5337 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5820 u60 60) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1123 u94 94),Z6917,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2233,Z3495⟩,⟨⟨(R u4 Z352 4),(R Z6130 u94 94),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,(R Z7192 u94 94),Z1394,Z1394⟩,Z2459,Z3882⟩,⟨⟨(R u78 Z634 78),Z6394,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1787 u39 39),(R Z7392 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2739 117),(R Z5071 u62 62)⟩,⟨⟨Z913,(R Z6690 u46 46),Z913,Z913⟩,⟨Z1972,Z7620,Z1972,Z1972⟩,(R u121 Z2942 121),(R (R Z5410 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5856 u50 50),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,Z6943,Z1163,Z1163⟩,(R (R Z2292 u106 106) u124 124),Z3586⟩,⟨⟨(R u65 Z422 65),Z6214,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,Z7229,Z1499,Z1499⟩,(R u128 Z2497 128),Z4251⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z6482,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1828 4),(R (R Z7449 u46 46) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2780 117),(R (R Z5169 u60 60) u124 124)⟩,⟨⟨(R Z968 u91 91),Z6776,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2021 103),(R Z7701 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z5491 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z6839 u94 94),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2062 103),Z7782,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3351⟩,⟨⟨(R u65 Z219 65),Z6002,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),Z7028,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u78 Z2378 78),Z3727⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z6278 u46 46),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1637 96),Z7273,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2635 u49 49) u59 59),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u15 Z722 15),Z6570,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7507,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z5289 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5795,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z6904,Z1070,Z1070⟩,⟨Z2194,Z7835,Z2194,Z2194⟩,Z3418⟩,⟨⟨(R u103 Z317 103),Z6070,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1322,(R Z7167 u46 46),Z1322,Z1322⟩,(R u15 Z2414 15),Z3826⟩,⟨⟨(R u68 Z581 68),(R Z6336 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1706,Z7334,Z1706,Z1706⟩,(R Z2713 u124 124),(R (R Z4697 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,Z7564,Z1955,Z1955⟩,(R u128 Z2902 128),(R Z5382 u26 26)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5829 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),Z6927,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2237,Z3531⟩,⟨⟨(R u68 Z366 68),Z6148,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1432 96),Z7196,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R (R Z2475 u46 46) u64 64),(R Z3966 u62 62)⟩,⟨⟨(R Z651 u79 79),Z6418,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1793,Z7420,Z1793,Z1793⟩,(R u117 Z2743 117),(R Z5080 u26 26)⟩,⟨⟨Z917,Z6718,Z917,Z917⟩,⟨Z1976,(R Z7643 u94 94),Z1976,Z1976⟩,(R u121 Z3036 121),(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5866 u60 60) u62 62) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,Z6973,Z1169,Z1169⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z3601⟩,⟨⟨(R u65 Z430 65),Z6226,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z7238 u94 94),Z1553,Z1553⟩,Z2502,(R (R Z4307 u26 26) u62 62)⟩,⟨⟨(R u15 Z706 15),Z6498,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1836 4),Z7456,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2785 117),(R (R (R Z5180 u50 50) u60 60) u124 124)⟩,⟨⟨(R u4 Z976 4),Z6787,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2025 103),Z7724,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u128 Z3244 128),(R Z5505 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5681 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z6851,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2068,Z7788,Z2068,Z2068⟩,Z3357⟩,⟨⟨(R Z250 u14 14),Z6018,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1222 96),Z7042,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u78 Z2389 78),Z3739⟩,⟨⟨(R u4 Z551 4),Z6294,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7280,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2658,Z4624⟩,⟨⟨(R u15 Z729 15),Z6584,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7520,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 (R u103 Z2848 103) 117),Z5303⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5802 u50 50),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z6908,Z1088,Z1088⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7844 u46 46),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3465⟩,⟨⟨(R u4 Z335 4),(R Z6086 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1338 u122 122),Z7179,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u103 Z2429 103),Z3832⟩,⟨⟨(R u68 Z590 68),Z6350,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1760 u106 106),(R Z7353 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2717 u124 124),(R (R (R Z4721 u60 60) u62 62) u124 124)⟩,⟨⟨Z864,Z6662,Z864,Z864⟩,⟨Z1963,Z7576,Z1963,Z1963⟩,Z2908,(R Z5390 u26 26)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5837 u62 62),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,Z6934,Z1134,Z1134⟩,Z2241,Z3547⟩,⟨⟨(R u68 Z378 68),Z6170,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1469 u25 25) u61 61),Z7200,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,Z2485,Z4175⟩,⟨⟨(R u78 Z683 78),Z6440,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1803 103),Z7429,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2748 117),(R Z5101 u91 91)⟩,⟨⟨Z938,Z6740,Z938,Z938⟩,⟨(R u103 Z2008 103),Z7657,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z5448 u50 50) u91 91)⟩⟩,⟨⟨⟨Z175,Z5954,Z175,Z175⟩,⟨Z1177,Z6983,Z1177,Z1177⟩,(R (R Z2321 u41 41) u61 61),Z3613⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z6242,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1568,(R Z7244 u46 46),Z1568,Z1568⟩,(R u121 (R u117 Z2551 117) 121),(R Z4352 u91 91)⟩,⟨⟨(R u15 Z710 15),Z6514,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1851 68),(R Z7464 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2789 117),(R Z5208 u91 91)⟩,⟨⟨(R u4 Z984 4),Z6799,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2029 103),(R (R Z7737 u46 46) u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u128 (R u96 Z3294 96) 128),(R Z5526 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19932 ok19932)
