import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36714 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 1144040759793533030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015642808479) (lf 1022408385615937568) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638249640) (lf 7674584212968361459744) (lf 15638249640) (lf 15638249640))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 119858847760436) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 15234482268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958547) (lf 1044936279626022948) (lf 958547) (lf 958547))) (node (node (lf 18522243090) (lf 12214902838) (lf 18522243090) (lf 18522243090)) (node (lf 12282405043) (lf 116560715776058) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587207) (lf 5903633721598635327502) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056379) (lf 1044943977012838448) (lf 2056379) (lf 2056379))) (node (node (lf 10738679948) (lf 1135024762768031830) (lf 10738679948) (lf 10738679948)) (node (lf 66524279136281) (lf 1135023668021133388) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846489067596) (lf 7674584207470803320854) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3178773) (lf 107758448508996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 119858310889516) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 1022420480512458788) (lf 14161600707) (lf 14161600707)) (node (lf 1941707) (lf 792721501656055840) (lf 1941707) (lf 1941707))) (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994319) (lf 981883682330198068) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027382927) (lf 6789077436038792790028) (lf 14027382927) (lf 14027382927)) (node (lf 2023635) (lf 7674674288259443916838) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 1736837) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 14363033686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 972895731106496662) (lf 1153009475066789902) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089087) (lf 140753059053616) (lf 2089087) (lf 2089087))) (node (node (lf 720663361889681550) (lf 8926462052) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94905178124558541550665754) (lf 981902374027870294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 828744800982728726) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 127557308235856) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 8264961095818015064110) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858438) (lf 127558583975984) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8389501029) (lf 7674701306558673305632) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 95668115922990) (lf 2214731791) (lf 2214731791)) (node (lf 96218744414351) (lf 12214632502) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 6789194529629104635916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549845) (lf 140748629196838) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393367) (lf 1089648) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 139652339056726) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 1153024868229808142) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304359002337) (lf 140749837140024) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15100813457) (lf 1008906382693105718) (lf 15100813457) (lf 15100813457)) (node (lf 9224227823600260169882) (lf 1022418279878557708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214162190496) (lf 127553415921686) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3326247))) (node (node (node (lf 1384581) (lf 3391845) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 103360737558588) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 972865486751203360) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 11678031918) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 1035927977907241014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1044939576550342668) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 846773493143404592) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 112159112495180) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841255) (lf 983140) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 6789095455934860443670) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 140753059151932) (lf 3227913) (lf 3227913))) (node (node (lf 95119098552483) (lf 1008918477321011276) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 1022401787874983958) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400242012121219142) (lf 792718203121172506) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3293509) (lf 286731) (lf 286731)) (node (lf 100617059360931) (lf 98967589650476) (lf 100617059360931) (lf 100617059360931)) (node (lf 860289795624386718) (lf 1022425977802244128) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 893003) (lf 7231871362397781671968) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 12080513076) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 15571116126) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 1044942876695887908) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 963870384875814966) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 8265123232001670463546) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 6789077437138304417806) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 936845485825196080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12617777292) (lf 119855693725786) (lf 12617777292) (lf 12617777292)) (node (lf 11511308765289616048152) (lf 1008918474234003532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 7674593214670058078230) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 1044949476047454278) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 11543642156) (lf 11342766245) (lf 11342766245)) (node (lf 55530505183301) (lf 1022425978204897318) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958059) (lf 7231952427191074488352) (lf 1958059) (lf 1958059))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 1035926877858742324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855844004038) (lf 6125039685380314759180) (lf 130855844004038) (lf 130855844004038)) (node (lf 2056371) (lf 1153024869840420902) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 15436775526) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 1153012773601722382) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529086) (lf 7674701319752812838968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 855771350710796430) (lf 138547391594608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559987) (lf 1135026961187274842) (lf 105016045559987) (lf 105016045559987)) (node (lf 106389051217826615441096736) (lf 1153024868766679062) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326241) (lf 127557845090392) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3162463) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 8043618181331607306286) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 1022420481854636088) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 7674728328156437577760) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 117658348478550) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 138550679928886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 7674638245168773726220) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7305739412282139934768) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1106040) (lf 14564139161) (lf 14564139161)) (node (lf 34638307680279) (lf 14630649946) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311374647448) (lf 1153030365788028942) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304291885280) (lf 1153025970828460092) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 11476967587) (lf 1736862) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 124803965763596) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 6789122479731647971354) (lf 811075) (lf 811075)) (lf 3522861))) (node (node (node (lf 756688309946728580) (lf 3539301) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 90673421238059478307651596) (lf 8265105211006091182126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 127558584090686) (lf 13758980235) (lf 13758980235)) (node (lf 2089199) (lf 127554086993952) (lf 2089199) (lf 2089199))) (node (node (lf 1204243) (lf 95666438078510) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 117660227125306) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1044943974596919308) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7969849220534656024624) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 123159530479712) (lf 14698373275) (lf 14698373275)) (node (lf 135802505322647) (lf 15436021862) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 6125039690877872898070) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 1153035866567475262) (lf 3178765) (lf 3178765))) (node (node (lf 6641602578041397330052) (lf 14228373616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 1022431474689376278) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 1153022670011826202) (lf 131407277777063) (lf 131407277777063)) (lf 3277113)))) (node (node (node (node (lf 9518817198302440800262) (lf 3227975) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 6715398561535624495238) (lf 7896026213243641315372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019320927797406) (lf 87967574769696) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 909355) (lf 1153012774809681952) (lf 909355) (lf 909355))) (node (node (lf 1207006484530044938) (lf 3539315) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8707709976289488486540) (lf 8043699249423435006004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 5903597691702104670220) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 140748494962724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100615985504407) (lf 1135007170716205110) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 117661435084876) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 6493947546356924235790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 972874282844225584) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357582479) (lf 119855693889626) (lf 88521357582479) (lf 88521357582479)) (node (lf 101717040857240) (lf 117661972168790) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843297) (lf 7231916392896497319958) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 140753059233862) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3211609) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 8043699245025388494892) (lf 11879653541) (lf 11879653541)) (node (lf 112163408068740) (lf 1022420481317765168) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056363) (lf 1044936279357587488) (lf 2056363) (lf 2056363))) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510351) (lf 8264979114614571089974) (lf 97318524510351) (lf 97318524510351)) (node (lf 130855843971214) (lf 7674566187574735667212) (lf 130855843971214) (lf 130855843971214)) (node (lf 9224480056518695862450) (lf 1044943976341749798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 14630838362) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 17047388286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 7969786151448175050766) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358953199) (lf 1153030368606601272) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 158336117121048) (lf 139646903238776) (lf 158336117121048) (lf 158336117121048)) (node (lf 103916399583387) (lf 1144052852273938552) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 1044943975268007958) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260709) (lf 15570026588) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3342687) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 117659421818926) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 138004280049720) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 7674737335355692335136) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 10604306552) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 8486466144289054965814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 1044931879968833548) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 828759094768107568) (lf 8121147447) (lf 8121147447))) (node (node (lf 1270046982567772170) (lf 17046741118) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015777091763) (lf 15033204832) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 1153035863346249742) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 936852082760745020) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 1294436) (lf 12013887651) (lf 12013887651)) (node (lf 1423205656064065580) (lf 1022405085873045518) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1859747) (lf 1044925283838492698) (lf 1859747) (lf 1859747)) (lf 3522863))) (node (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 981880384332185646) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 124807858061382) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171728) (lf 140753058922528) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812127763) (lf 918833288956182580) (lf 1812127763) (lf 1812127763)) (node (lf 97318457376912) (lf 126456320278586) (lf 97318457376912) (lf 97318457376912)) (node (lf 1098997070630109380) (lf 972854491500707852) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693419988130136120) (lf 1153025970023153712) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 120407194820747) (lf 139652204896382) (lf 120407194820747) (lf 120407194820747)) (node (lf 9076653869361651925142) (lf 16912449648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 7231844335302459260950) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 140750239793214) (lf 3293453) (lf 3293453))) (node (node (lf 810742502202318980) (lf 1144031963700510806) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 69823216672815) (lf 1022413882771505178) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 1153035864151556122) (lf 131407143297191) (lf 131407143297191)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 102266124582956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5570601027) (lf 140752723378208) (lf 5570601027) (lf 5570601027)) (node (lf 109412288176133264657432618) (lf 7305703374689027883040) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 3424633) (lf 13758472331) (lf 13758472331)) (node (lf 26941189349415) (lf 9298077846437966217268) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027648652) (lf 1152999579327774732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 7674638259462424887334) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 963872583764852794) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286629) (lf 13691125836) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 7231844330904412749838) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131196) (lf 127555160735792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014032031895) (lf 1035951068658057312) (lf 105014032031895) (lf 105014032031895)) (node (lf 1531963) (lf 1135026967092887642) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1153018271696814102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 1153040265822011472) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 94565517000748) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 1022431476434206768) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 7969840204539308245024) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745353871) (lf 3441023) (lf 11745353871) (lf 11745353871)) (node (lf 105015240155279) (lf 14228570166) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 738667311011233804) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131061) (lf 91265774092326) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825475609) (lf 1089636) (lf 3825475609) (lf 3825475609)) (node (lf 1098981675520925860) (lf 126458199326806) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 66526963769369) (lf 1153018271159943182) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106302) (lf 1153035866164822072) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805829785) (lf 116559910780974) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029098) (lf 1022407284762116108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709555343520) (lf 1153040261929697302) (lf 123709555343520) (lf 123709555343520)) (lf 3211559))) (node (node (node (lf 1253511) (lf 3473761) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 126455514972206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 936852083230507068) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 936836689732173856) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 11543830572) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688745) (lf 1008906379606097974) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 1044936278015410188) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 7231970450385677025328) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 981896877879017548) (lf 10671579283) (lf 10671579283)) (node (lf 135802505339063) (lf 138553498501216) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 140753058775054) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 1044953873422942268) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 16912728188) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107373) (lf 124804099964942) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426148) (lf 6936768489915630878746) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260721))) (node (node (node (lf 10403029131) (lf 3441003) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 127558584238160) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 792723700545093668) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161207443) (lf 98964972896308) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 139650460008506) (lf 3959857203) (lf 3959857203)) (node (lf 134154714497220) (lf 140746884349964) (lf 134154714497220) (lf 134154714497220)) (node (lf 1007675) (lf 1044942877501194288) (lf 1007675) (lf 1007675))) (node (node (lf 12684894363) (lf 117656670568534) (lf 12684894363) (lf 12684894363)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1153009475603660822) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244303) (lf 1044943978355015748) (lf 3244303) (lf 3244303))) (node (node (lf 88858040197222780681601030) (lf 1144034162723766362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866551) (lf 124804905271322) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 6493992592248802672672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309885))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 96218610196643) (lf 95669054717996) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551833775) (lf 1022413883174158368) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908904) (lf 1044925284241145888) (lf 1908904) (lf 1908904))) (node (node (lf 13624270987) (lf 3441009) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 123157382692916) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 15571116124) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 1044938478649311268) (lf 958515) (lf 958515))) (node (node (lf 151736094490642) (lf 12214919222) (lf 151736094490642) (lf 151736094490642)) (node (lf 12550840499) (lf 1135023666813173818) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 6051207674188580175886) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 1153030368069730352) (lf 2072701) (lf 2072701))) (node (node (lf 12617777306) (lf 1135024762902249558) (lf 12617777306) (lf 12617777306)) (node (lf 66524279119913) (lf 8265123241897275113548) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034775) (lf 738672808435154966) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 127556502913092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 123156845821996) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 1022431475628900388) (lf 14161633475) (lf 14161633475)) (node (lf 1941675) (lf 1044931881311010848) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 1008905280094470196) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730767) (lf 1044917586317459468) (lf 16040730767) (lf 16040730767)) (node (lf 2023603) (lf 1044936279760240678) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 1736711) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447603) (lf 14631469146) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068054) (lf 738668410522861582) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975096895) (lf 846777891189915704) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 855771900802187414) (lf 138547391594596) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94905178124558541550600218) (lf 8486511197877514797142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555735073) (lf 1044936278686498838) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211553) (lf 140751447769168) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 3959791659) (lf 819750797209681966) (lf 3959791659) (lf 3959791659)) (node (lf 12027736550504384708614) (lf 138004279984176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693645) (lf 855771896305139744) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 1294469) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 126456051843126) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206733) (lf 6936768482219049484300) (lf 15101206733) (lf 15101206733)) (node (lf 16980549813) (lf 140753058971686) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 917511) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 123159932829786) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622493337) (lf 855762000700489742) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304291885280) (lf 127555697623096) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1008894837821472912) (lf 12483543098) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1548349) (lf 846753702403866636) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 140747555454998) (lf 1859683) (lf 1859683)) (lf 3375405))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 963886880167477294) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679563) (lf 127555966099516) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 1044953871543894048) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 11677319175) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 1135007169977974838) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1153025967607234572) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 846773493277622320) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 1135019265209892940) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841239) (lf 16912449636) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 7674539171474529533974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 1044942878440718398) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063587) (lf 1135019266887614540) (lf 99517145063587) (lf 99517145063587)) (node (lf 16980091061) (lf 1022405086409916438) (lf 16980091061) (lf 16980091061)) (node (lf 13208400242012121219110) (lf 1044931880908357658) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 127005338427555) (lf 6863008545114027376684) (lf 127005338427555) (lf 127005338427555)) (node (lf 1144019321196298414) (lf 1022431475360464928) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 892971) (lf 7674593220167616217120) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 12080578612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 17181925470) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 1044949473765752868) (lf 811091) (lf 811091))) (node (node (lf 10256632912558071889926) (lf 100064618741814) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388643) (lf 1008908578629353530) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 7674521152677973508110) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020088513050675216444) (lf 1044949474571059248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88521357615255) (lf 1035947770123173978) (lf 88521357615255) (lf 88521357615255)) (node (lf 101717107974313) (lf 1135019264605716556) (lf 101717107974313) (lf 101717107974313)) (node (lf 1576312652513886294) (lf 1044926383081701398) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326229) (lf 1044953874094030918) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 11543707692) (lf 11879653543) (lf 11879653543)) (node (lf 1459208065542299714) (lf 1022431475763118118) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1859787) (lf 7674674284960909033504) (lf 1859787) (lf 1859787))) (node (node (lf 1215997189231337478) (lf 3441021) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 91277957943850287122169870) (lf 1144013269855240244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114362766901390) (lf 6493974566855176880140) (lf 114362766901390) (lf 114362766901390)) (node (lf 1859795) (lf 7674701309857208188966) (lf 1859795) (lf 1859795))) (node (node (lf 204823) (lf 14362402902) (lf 204823) (lf 204823)) (node (lf 134702859493557) (lf 1736816) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 6789194530728616263694) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1044939579503132728) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 139646903238768) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 123152819322976) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944728738600517664) (lf 7674701301061115166742) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178789) (lf 140751984623704) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3244383) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 8264979110216524578862) (lf 12550774955) (lf 12550774955)) (node (lf 15503909063) (lf 101161714286648) (lf 15503909063) (lf 15503909063)) (node (lf 7315497005) (lf 882793494069411872) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 123155906601056) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734800) (lf 7969786150348663422988) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523817079) (lf 7674674293757002055728) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 14630715482) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687640) (lf 936826793993306126) (lf 123159866687640) (lf 123159866687640)) (node (lf 17249059040) (lf 1153029269363392572) (lf 17249059040) (lf 17249059040))) (node (node (lf 12013838499) (lf 14362591318) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810925) (lf 127552744873996) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 7231844337501482516506) (lf 811043) (lf 811043)) (lf 3359023))) (node (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 963865985822670894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663171) (lf 140754334236734) (lf 1663171) (lf 1663171)) (node (lf 17114718383) (lf 140748226527264) (lf 17114718383) (lf 17114718383))) (node (node (lf 188435) (lf 1135002772669693998) (lf 188435) (lf 188435)) (node (lf 97318457409704) (lf 119859250413626) (lf 97318457409704) (lf 97318457409704)) (node (lf 8043744303020015894674) (lf 936825694615896076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583256) (lf 855780692398161968) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008776339) (lf 14228168816) (lf 102815008776339) (lf 102815008776339)) (node (lf 135801968320663) (lf 138553901154406) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453652033738) (lf 6493974572352735019030) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195149) (lf 1153040264614051902) (lf 3195149) (lf 3195149))) (node (node (lf 774711505958748292) (lf 138552693473404) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148527) (lf 124804636835862) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288199) (lf 1153024869035114522) (lf 135805324288199) (lf 135805324288199)) (lf 3309881)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 8043600165833586163756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 127558583844896) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 6789194540624220913696) (lf 811083) (lf 811083))) (node (node (lf 1207006484530069517) (lf 3252619) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8707709974640019669132) (lf 8265060178308352278580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 6493893502061884063756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 127554355445796) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 12483338298) (lf 118208171548823) (lf 118208171548823)) (node (lf 6863008549520194945170) (lf 119860458373196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038389123694614) (lf 6125039686479826386958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224653501) (lf 1044953872617635888) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282391) (lf 119855828107354) (lf 105014166282391) (lf 105014166282391)) (node (lf 833265998702641304) (lf 1135024768069632086) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690051161) (lf 7674638250666331865110) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277079) (lf 972891874896052304) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3227993) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 8265060173910305767468) (lf 12416524453) (lf 12416524453)) (node (lf 116561454579844) (lf 846773495223779376) (lf 116561454579844) (lf 116561454579844)) (node (lf 1663147) (lf 1153022670414479392) (lf 1663147) (lf 1663147))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 837769593765707830) (lf 105015240155303) (lf 105015240155303)) (node (lf 130855441318030) (lf 720652912367501324) (lf 130855441318030) (lf 130855441318030)) (node (lf 2007157) (lf 1044949473899970598) (lf 2007157) (lf 2007157))) (node (node (lf 270361) (lf 15033475168) (lf 270361) (lf 270361)) (node (lf 1098981675520925874) (lf 119861129461846) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526426882121) (lf 792711605917188110) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358953151) (lf 7969930289725995352120) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 158336117121040) (lf 11544018988) (lf 158336117121040) (lf 158336117121040)) (node (lf 105015911276715) (lf 138001326563388) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345441441) (lf 1044949472826228758) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309861) (lf 17180639324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3375457) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 119858445107246) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 855787289937690684) (lf 5973286983) (lf 5973286983)) (node (lf 138554371571884) (lf 1044943975939096608) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 9731956877) (lf 139648581017726) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 963870383869182006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 1153018271025725452) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 1044936280431329328) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064574753816586) (lf 17046683655) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717107957911) (lf 126458870415456) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 78071634558990) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 1044949475376365628) (lf 3260675) (lf 3260675))) (node (node (lf 8338730055520019054755) (lf 15436333158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 1022413881966198798) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 6494001596149522546714) (lf 59930162274341) (lf 59930162274341)) (lf 3178801))) (node (node (node (lf 2885902347) (lf 3539303) (lf 2885902347) (lf 2885902347)) (node (lf 103915460059301) (lf 1008901981559586862) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504331) (lf 127558584156230) (lf 14698504331) (lf 14698504331)) (node (lf 1657386792662171696) (lf 1044926384021225508) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5570256915) (lf 963869285229969460) (lf 5570256915) (lf 5570256915)) (node (lf 97318323159184) (lf 12483166266) (lf 97318323159184) (lf 97318323159184)) (node (lf 118761551708356) (lf 1044953870201716748) (lf 118761551708356) (lf 118761551708356)) (node (lf 1024123) (lf 7674728336952530599984) (lf 1024123) (lf 1024123))) (node (node (lf 120409073901723) (lf 981902375571374166) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 17046683760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 7674566193072293806102) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326221) (lf 127556100276286) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 1008926173902405722) (lf 1368103) (lf 1368103)) (node (lf 1432179320012849198) (lf 846761398985261082) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9076870068535266394310) (lf 1044953871141240858) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 140754333990944) (lf 13356277955) (lf 13356277955)) (node (lf 1958125) (lf 7674638256163890004000) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349391) (lf 116560313057332) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027415751) (lf 5903633720499123699724) (lf 14027415751) (lf 14027415751)) (node (lf 2007219) (lf 792724800056721446) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 102263507845178) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094107701) (lf 13691191372) (lf 4094107701) (lf 4094107701)) (node (lf 119311441649815) (lf 7674566188674247294990) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975676) (lf 140749300269104) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014032031887) (lf 1135030260460388448) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399003) (lf 1135030265627770976) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 6936804516513626652694) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 114355518275664) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 98967723868206) (lf 15637881001) (lf 15637881001)) (node (lf 12027664485213765386246) (lf 96763667775536) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389533805) (lf 846764697050382368) (lf 8389533805) (lf 8389533805))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 117659958689846) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 1044925282898968588) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 127554489647142) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 1106020) (lf 5972959257) (lf 5972959257)) (node (lf 1499191) (lf 14362214486) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 7674674275065304383502) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153061709118619838) (lf 1153040264211398712) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805829777) (lf 12080889908) (lf 10805829777) (lf 10805829777)) (node (lf 9224227824150620029082) (lf 792710506875322380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589619360) (lf 82469681070102) (lf 140752589619360) (lf 140752589619360)) (lf 3227943))) (node (node (node (lf 1384583) (lf 3490145) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 11677859886) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1022431477239513148) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1044949473497317408) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 94566926385196) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688721) (lf 9371954895824997842998) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698586323) (lf 1153022669072302092) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 7305757426680649449520) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579275) (lf 1008918475643289676) (lf 10671579275) (lf 10671579275)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 5903651740395191353366) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 1153040264479834172) (lf 3383707) (lf 3383707))) (node (node (lf 10773132750418941878306) (lf 17046945918) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 139100906021037) (lf 127558583697422) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604253569890156580) (lf 7674638252865355120666) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375413))) (node (node (node (lf 11476770955) (lf 3457387) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 112162266251316) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 138004280246352) (lf 51132727140365) (lf 51132727140365)) (node (lf 1657386792527724592) (lf 1044931881579446308) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013756563) (lf 98964972961844) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 954875283671449658) (lf 3959873587) (lf 3959873587)) (node (lf 134154915848388) (lf 127552744833036) (lf 134154915848388) (lf 134154915848388)) (node (lf 2072827) (lf 1153029268558086192) (lf 2072827) (lf 2072827))) (node (node (lf 12684845197) (lf 117656804786262) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 963886882180743244) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057741) (lf 6789140491931134230550) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260687) (lf 936856480941473860) (lf 3260687) (lf 3260687))) (node (node (lf 88859811084653856798556166) (lf 123155906330720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 127558583795738) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908966) (lf 6789140497428692369440) (lf 1908966) (lf 1908966)) (lf 3309887))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 100617059377319) (lf 783720900679024684) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833759) (lf 1022418281220735008) (lf 140200551833759) (lf 140200551833759)) (node (lf 909421) (lf 1153011675298037792) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 12080414772) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 17180680284) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1153024869706203172) (lf 974947) (lf 974947))) (node (node (lf 18522472466) (lf 918834388467810358) (lf 18522472466) (lf 18522472466)) (node (lf 12148170915) (lf 1144030866067931194) (lf 12148170915) (lf 12148170915)) (node (lf 65427317923927) (lf 6124994650483552600078) (lf 65427317923927) (lf 65427317923927)) (node (lf 68727329366109) (lf 7969930285327948841008) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103364831690892) (lf 1144031962022789206) (lf 103364831690892) (lf 103364831690892)) (node (lf 66524279119897) (lf 1008918473428697164) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701915) (lf 1044925283570057238) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 140750642446404) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3260753) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 11543543852) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 127558583877668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 1153018272367902752) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 98963563511860) (lf 34637770711055) (lf 34637770711055)) (node (lf 13624729743) (lf 6493947545257412608012) (lf 13624729743) (lf 13624729743)) (node (lf 2056419) (lf 1153022670817132582) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551489900678) (lf 1736839) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 15034122336) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1044925283033186318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826438225983) (lf 1044938479991488568) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 855771900802187406) (lf 126452763656294) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178115550791936065562) (lf 8486511200076538052698) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287299617) (lf 1153022669743390742) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 140753059315792) (lf 3244321) (lf 3244321)))) (node (node (node (lf 139271) (lf 3277149) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 102266258800686) (lf 3959808043) (lf 3959808043)) (node (lf 14430036163) (lf 140754334122032) (lf 14430036163) (lf 14430036163)) (node (lf 7315693613) (lf 1044939577892519968) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 1294343) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 12214730806) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 7231916387398939181068) (lf 14027432081) (lf 14027432081)) (node (lf 16443416757) (lf 6936804530807277813808) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416458905) (lf 1106032) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 14630551642) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 1044939576684560398) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249059068) (lf 140749837156408) (lf 17249059068) (lf 17249059068))) (node (node (lf 2617548835) (lf 1008908581716361274) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 1022425976460066828) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 140753058840598) (lf 827491) (lf 827491)) (lf 3440941))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 116559910404142) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 127558584074300) (lf 13758980291) (lf 13758980291)) (node (lf 1958119) (lf 1153040262600785952) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 11678048302) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526761) (lf 112162668904506) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 882782499087351820) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1044938479454617648) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 100617327796375) (lf 17046683748) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1044919786011836438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 891817185998585918) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 119860995801178) (lf 99517413499043) (lf 99517413499043)) (node (lf 16980091053) (lf 1022413882503069718) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 1153018271965249562) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 100067101294636) (lf 127005875298467) (lf 127005875298467)) (node (lf 1144019321196298398) (lf 1022435873407041568) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 909411) (lf 747685505248051232) (lf 909411) (lf 909411))) (node (node (lf 1206988890464952330) (lf 3424627) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8707709976289488486564) (lf 138550545711156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 17181769955) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 1153035864822644772) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 100064484589622) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12282388627) (lf 9371954898024021098554) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1044917586451677198) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050138345532) (lf 1153035865627951152) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88521357615247) (lf 119855693824090) (lf 88521357615247) (lf 88521357615247)) (node (lf 833265998702641304) (lf 1135019264605880396) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576329145255452762) (lf 6789194535126662774806) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3162391) (lf 127556637130822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 138550008840236) (lf 12416524455) (lf 12416524455)) (node (lf 1459221259681833026) (lf 127558583894054) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1859755) (lf 828750298540867616) (lf 1859755) (lf 1859755))) (node (node (lf 1215997189164187654) (lf 3473789) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 91277957943849737030778894) (lf 102266795671606) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074081079438) (lf 6789122472035066576908) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1859763) (lf 7969849215037097885734) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025317) (lf 1736824) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 6936768483318561112078) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544365527102) (lf 1153025970560024632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 158331889188880) (lf 138547391594616) (lf 158331889188880) (lf 158331889188880)) (node (lf 103916399648939) (lf 1144037459111051360) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 855766398747000854) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195173) (lf 140751984640088) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3277151) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 112161863598126) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 101161714303032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484301) (lf 882793494203629600) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 10604306532) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 981901279213862966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 792710506405560332) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7969822198936891752496) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 16912449543) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866671256) (lf 936826794127523854) (lf 123159866671256) (lf 123159866671256)) (node (lf 17249042656) (lf 1153030368875036732) (lf 17249042656) (lf 17249042656))) (node (node (lf 11476983971) (lf 14631026778) (lf 11476983971) (lf 11476983971)) (node (lf 1423171021246464044) (lf 127558583681036) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892579) (lf 7674566195271317061658) (lf 1892579) (lf 1892579)) (lf 3408175))) (node (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 8265123225404600696878) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794251) (lf 127558584139844) (lf 1794251) (lf 1794251)) (node (lf 1958063) (lf 127554087010336) (lf 1958063) (lf 1958063))) (node (node (lf 221203) (lf 12080685108) (lf 221203) (lf 221203)) (node (lf 797232803100295312) (lf 123157785346106) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 1044949472155140108) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583224) (lf 855780692532379696) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 120407194820755) (lf 14228185200) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 139653412798566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453652033690) (lf 6789122477532624715798) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244301) (lf 104459913625662) (lf 3244301) (lf 3244301))) (node (node (lf 810740302977712260) (lf 981902377114878038) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216705591) (lf 127558583762966) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 1044939577489866778) (lf 135805324288167) (lf 135805324288167)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 8264961094718503436332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294659) (lf 138004279853088) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 6936768493214165762080) (lf 811051) (lf 811051))) (node (node (lf 9731940491) (lf 3375481) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 918833286741590068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 7674485122781442850828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056437) (lf 140753058955300) (lf 2056437) (lf 2056437))) (node (node (lf 118209782161559) (lf 12483354682) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 6493974567954688507918) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527037) (lf 1153040263674527792) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014166282383) (lf 1144034161046044762) (lf 105014166282383) (lf 105014166282383)) (node (lf 101717040758936) (lf 1008926177526284378) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690051153) (lf 7969786155846221561878) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293463) (lf 972891875030270032) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3277145) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 918828889500385324) (lf 15637749925) (lf 15637749925)) (node (lf 954875284410613892) (lf 1130506872374657072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023323630321834) (lf 7231970441589584003104) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 837769594302578742) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1044923083875680268) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 1044953871946547238) (lf 8389599349) (lf 8389599349))) (node (node (lf 466969) (lf 15033171975) (lf 466969) (lf 466969)) (node (lf 1098979476296319140) (lf 123159664394326) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 792711606051405838) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304358887615) (lf 936849883737489464) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1297089471455625232) (lf 1008900885134966828) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911276699) (lf 15571116155) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345375905) (lf 1153035863883120662) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326245) (lf 17181769820) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083657228294) (lf 3408225) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 12550758563) (lf 123156980039726) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 882808887701962812) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 7969930276531855818784) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 139648581034110) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 8265123229802647207990) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 7674674273965792755724) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1153022671488221232) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834265106) (lf 17046757502) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105015777091751) (lf 15033303136) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398278219) (lf 140747018567694) (lf 51133398278219) (lf 51133398278219)) (node (lf 3416479) (lf 1153035866433257532) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1294448) (lf 1351717) (lf 1351717)) (node (lf 12685107381) (lf 846754801915494414) (lf 12685107381) (lf 12685107381)) (node (lf 64328208785445) (lf 1044926383350136858) (lf 64328208785445) (lf 64328208785445)) (lf 3211569))) (node (node (node (lf 5033385995) (lf 3359083) (lf 5033385995) (lf 5033385995)) (node (lf 103915460059277) (lf 9371954891426951331886) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 124808529150032) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 6936768495413189017636) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 981883683739484212) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 12483231802) (lf 1466419) (lf 1466419)) (node (lf 134154915848402) (lf 76972122931212) (lf 134154915848402) (lf 134154915848402)) (node (lf 1040507) (lf 882802290162434096) (lf 1040507) (lf 1040507))) (node (node (lf 8043618172539877081226) (lf 1008923973335646294) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 16912449656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 720658409925640214) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162383) (lf 140750239809598) (lf 3162383) (lf 3162383))) (node (node (lf 56628003282983) (lf 119857371545690) (lf 56628003282983) (lf 56628003282983)) (node (lf 105015911309487) (lf 1022431474957811738) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266394278) (lf 140747823874074) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 14228488236) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 1022418281489170468) (lf 13624713411) (lf 13624713411)) (node (lf 1941731) (lf 7969786161343779700768) (lf 1941731) (lf 1941731))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 963869283820683316) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027415695) (lf 6051207673089068548108) (lf 14027415695) (lf 14027415695)) (node (lf 2056439) (lf 1044931881713664038) (lf 2056439) (lf 2056439))) (node (node (lf 118209782210711) (lf 13690830855) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639461) (lf 138552156323916) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415255) (lf 720654011879129102) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910140) (lf 127555160752176) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 105014031999119) (lf 1144037459580928096) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576115739) (lf 126458065191014) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332689952801) (lf 7231952421693516349462) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 127557308219472) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 100067235512366) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736542807803314182) (lf 124806381666352) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194637) (lf 1044938478380875808) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 119858981978166) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 1153011673955860492) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566517) (lf 140748629180454) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 15436128358) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796967) (lf 14362280022) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509781) (lf 1044936278149627918) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153061709118554302) (lf 101161378742328) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 15100813471) (lf 1008905283181477940) (lf 15100813471) (lf 15100813471)) (node (lf 9224227824150619963546) (lf 1022413881831981068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589553824) (lf 127553415905302) (lf 140752589553824) (lf 140752589553824)) (lf 3260711))) (node (node (node (lf 1187973) (lf 3514795) (lf 1187973) (lf 1187973)) (node (lf 26941055131661) (lf 11677925422) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107537483) (lf 972880880249536572) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 1153035864554209312) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 94566926450732) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 100063075139638) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1153024868095590412) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 7674692308155511570480) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550660251) (lf 112159112331340) (lf 12550660251) (lf 12550660251)) (node (lf 135802102669479) (lf 15435874404) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 6051225692985136201750) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 140750105575484) (lf 3178761) (lf 3178761))) (node (node (lf 10773348923201055662114) (lf 116561924046924) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 16980091067) (lf 140752723230734) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 7969786158045244817434) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717))) (node (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 14228553780) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 140754334384208) (lf 51132458639373) (lf 51132458639373)) (node (lf 974965) (lf 1153018272636338212) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1135006071070359604) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 963886880972783674) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 140746884366348) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 7674737344151785357360) (lf 2089211) (lf 2089211))) (node (node (lf 12684894349) (lf 117656670634070) (lf 12684894349) (lf 12684894349)) (node (lf 66524279136309) (lf 981901280690257996) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567305453124927564) (lf 6936714444521079078934) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3293455) (lf 1044949475913236548) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120682653817520134) (lf 1135030262003892320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 140747823931418) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638249640) (lf 6936714450018637217824) (lf 15638249640) (lf 15638249640)) (lf 3350935))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 6715425585324827770924) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 846764697520144416) (lf 140200551768223) (lf 140200551768223)) (node (lf 893027) (lf 6494001599448057430048) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3482023) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 126455917625396) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 17181925468) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1044939578160955428) (lf 974931) (lf 974931))) (node (node (lf 18522472472) (lf 963870384741597238) (lf 18522472472) (lf 18522472472)) (node (lf 12148170899) (lf 8265105217603160948794) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 6493929531958414721038) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347548) (lf 936845485690978352) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12617728140) (lf 1008926172358901850) (lf 12617728140) (lf 12617728140)) (node (lf 11511025036863824265240) (lf 8486511192379956658252) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701911) (lf 7305658333195195957270) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 140753059217476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 126455380754476) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 846767996055027750) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 6936804522011184791584) (lf 1958091) (lf 1958091))) (node (node (lf 1215980696489771014) (lf 3391869) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 61026049777679) (lf 1135006070466183220) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 6051252709085342334988) (lf 16040648847) (lf 16040648847)) (node (lf 2056403) (lf 1044938478783528998) (lf 2056403) (lf 2056403))) (node (node (lf 7896026205551422750854) (lf 14362386518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995749) (lf 1736804) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270018969750) (lf 1044926382544830478) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529118) (lf 1153024871048380472) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771900802154638) (lf 1144040758115811430) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124557991190806554) (lf 9371954915616207143002) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517712) (lf 1044938477709787158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277089) (lf 118753564786776) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204807) (lf 3342685) (lf 204807) (lf 204807)) (node (lf 11745468587) (lf 954865387261345838) (lf 11745468587) (lf 11745468587)) (node (lf 15503777987) (lf 846777891659677752) (lf 15503777987) (lf 15503777987)) (node (lf 8389501005) (lf 1153025968949411872) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 1294471) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 12214796342) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 7305703363693911605260) (lf 15101206673) (lf 15101206673)) (node (lf 138554908508340) (lf 7231952435987167510576) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14563942553) (lf 1089656) (lf 14563942553) (lf 14563942553)) (node (lf 65424767508503) (lf 126458467762266) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905638552) (lf 1153025967741452302) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304291885280) (lf 140753059119160) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 11208532131) (lf 13691502668) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 124803965747212) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 6493974574551758274586) (lf 843875) (lf 843875)) (lf 3457325))) (node (node (node (lf 1384601) (lf 3506533) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 116559910469678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 140754334220348) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 87967239208992) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 963865986829303854) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524526737) (lf 14228602938) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 1153029266142167052) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 1153024870511509552) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 119860995596378) (lf 14698111115) (lf 14698111115)) (node (lf 105015642742935) (lf 15435956326) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 6051252714582900473878) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 1044949475510583358) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 123159530684512) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135011022429913260) (lf 846759199962005526) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407277777095) (lf 1044936278954934298) (lf 131407277777095) (lf 131407277777095)) (lf 3227961)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 7527091331768779194412) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019321196232862) (lf 87967574753312) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909387) (lf 1044926383752790048) (lf 909387) (lf 909387))) (node (node (lf 1207006482650996746) (lf 3473779) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 8707655931444491223180) (lf 139650057355316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 17181925608) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 127554355429412) (lf 679987) (lf 679987))) (node (node (lf 10256777044238889312262) (lf 1135007170581987382) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12550824099) (lf 14228750412) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1153003977508569102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 972874282710007856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014166282395) (lf 119855828041818) (lf 105014166282395) (lf 105014166282395)) (node (lf 101717040857256) (lf 981902380738756694) (lf 101717040857256) (lf 101717040857256)) (node (lf 1576329145255452758) (lf 6936768487716607623190) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3211543) (lf 140750776664134) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3178841) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 139649520484396) (lf 15637749927) (lf 15637749927)) (node (lf 117111747289283) (lf 846773493613166640) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056395) (lf 828750298675085344) (lf 2056395) (lf 2056395))) (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155307) (lf 8043618185729653817398) (lf 105015240155307) (lf 105015240155307)) (node (lf 130855844003982) (lf 7231844329804901122060) (lf 130855844003982) (lf 130855844003982)) (node (lf 1728691) (lf 1044939578295173158) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 14630469639) (lf 3825410071) (lf 3825410071)) (node (lf 846777897163571364) (lf 16913170556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769431) (lf 7674638246268285353998) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457101795695841518534718) (lf 1044942878038065208) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297089471455625232) (lf 138547525812344) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399648923) (lf 126451891093604) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345441489) (lf 1044939577221431318) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227941) (lf 140753059381336) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3318163) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 14228504622) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 127558584041528) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 1044942876427452448) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436088337) (lf 10604306544) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 1035944474742407222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 792710506539778060) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 828759094633889840) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707979) (lf 16912539772) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 139652607492186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1044949472289357838) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7969930291925018607676) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 15033679968) (lf 12013854883) (lf 12013854883)) (node (lf 1423205656064114740) (lf 140754333827084) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1859779) (lf 1044923084815204378) (lf 1859779) (lf 1859779)) (lf 3457327))) (node (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 981880383795314734) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663115) (lf 1022431477910601798) (lf 1663115) (lf 1663115)) (node (lf 62129722499121) (lf 140748226543648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 679955) (lf 12080701492) (lf 679955) (lf 679955)) (node (lf 97318457409680) (lf 12483067962) (lf 97318457409680) (lf 97318457409680)) (node (lf 134704738771141) (lf 1153035863212032012) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496543863466033208) (lf 1044939578966261808) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776331) (lf 138552693284988) (lf 102815008776331) (lf 102815008776331)) (node (lf 9076653869361651925158) (lf 983152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 137453651968154) (lf 6936696430122569564182) (lf 137453651968154) (lf 137453651968154)) (node (lf 3260685) (lf 127556100259902) (lf 3260685) (lf 3260685))) (node (node (lf 810742502000967812) (lf 1008923974879150166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216705583) (lf 140754333909014) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 1044949473094664218) (lf 128108608413863) (lf 128108608413863)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447494) (lf 8486322023603420708908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5033730115) (lf 140748226584608) (lf 5033730115) (lf 5033730115)) (node (lf 614443) (lf 7231916398394055458848) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 3408249) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 8486421107193269551156) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1044913188270882828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 6936768496512700645414) (lf 2007267) (lf 2007267))) (node (node (lf 100615985488019) (lf 918836587491065914) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579237) (lf 13691027532) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 6789122473134578204686) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 96763332231216) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87421577519247) (lf 1035951068523839584) (lf 87421577519247) (lf 87421577519247)) (node (lf 101716906541208) (lf 119860995424346) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690051105) (lf 792716003963699222) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326231) (lf 1044953874765119568) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3293529) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 1008900882047959084) (lf 12416589993) (lf 12416589993)) (node (lf 116561924366468) (lf 1022425978875985968) (lf 116561924366468) (lf 116561924366468)) (node (lf 1941613) (lf 7674692299359418548256) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 112162400469046) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 1153009474932572172) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 1153040263003439142) (lf 8121131109) (lf 8121131109))) (node (node (lf 729113) (lf 15033491552) (lf 729113) (lf 729113)) (node (lf 1098981675319574692) (lf 14362116182) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769417) (lf 1044931880103051278) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153061709118619886) (lf 1044949475107930168) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1297089471455625232) (lf 11678236718) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911211163) (lf 1022405085738827788) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589619408) (lf 1044953870872805398) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162407) (lf 17181769822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3440993) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 11677761582) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 891816086956720188) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 936836689597956128) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 11543814188) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 8486511180285328752694) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 828739303424589836) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 7010609521500759752752) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834265098) (lf 963882479369502796) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015777091735) (lf 15033368672) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 140747018584078) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 972880879779774524) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 1294456) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 1022431474152505358) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426180) (lf 6789194537325686030362) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244337))) (node (node (node (lf 9597722763) (lf 3391851) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 100067638165556) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 124808529166416) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510795824) (lf 7674638258362913259556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 1008905281503756340) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 138550948364346) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 127552744816652) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1007707) (lf 882802290296651824) (lf 1007707) (lf 1007707))) (node (node (lf 10805797005) (lf 117656670470230) (lf 10805797005) (lf 10805797005)) (node (lf 9076653868811560468630) (lf 17046683768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1044923084546768918) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211535) (lf 140753059168318) (lf 3211535) (lf 3211535))) (node (node (lf 56628540203047) (lf 1135026963469008986) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309471) (lf 84669039869978) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076843046387410583718) (lf 140753058873370) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 117659287601196) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 846766896543399972) (lf 14161584323) (lf 14161584323)) (node (lf 2056429) (lf 792721501521838112) (lf 2056429) (lf 2056429))) (node (node (lf 13758505101) (lf 3506553) (lf 13758505101) (lf 13758505101)) (node (lf 26941189316623) (lf 8265123228703135580212) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730823) (lf 6493929530858903093260) (lf 16040730823) (lf 16040730823)) (node (lf 2023651) (lf 1153018272770555942) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 13691314252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074917) (lf 139651667968076) (lf 4094074917) (lf 4094074917)) (node (lf 1108004270019068102) (lf 1044923084009897998) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1139548161054703804) (lf 140749300285488) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7010483411371519295630) (lf 8926396516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550665770) (lf 1135033564162654310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800657) (lf 7674674279463350894614) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277083) (lf 140751447752784) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 8043600166933097791534) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 124806381682736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 1153024869437767712) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904807) (lf 123157516910646) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192721) (lf 1044926382410612748) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 127554489663526) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796951) (lf 138552827412566) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441764505) (lf 1153022669206519822) (lf 119311441764505) (lf 119311441764505)) (node (lf 1148555360443678910) (lf 127555697606712) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100813465) (lf 12215107638) (lf 15100813465) (lf 15100813465)) (node (lf 9224218816401005428890) (lf 792710508485935116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214162190496) (lf 140747555438614) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3309863))) (node (node (node (lf 1253509) (lf 3375461) (lf 1253509) (lf 1253509)) (node (lf 33538393350181) (lf 138550143057966) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 103360737542204) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 972865486616985632) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 819750798753185838) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 1035927977370370102) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 855760901188861964) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7969840213335401267248) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698143899) (lf 1035940073407561804) (lf 14698143899) (lf 14698143899)) (node (lf 135802102669463) (lf 917604) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 6493947550754970746902) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 140750105591868) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173218) (lf 981896879556739148) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12685058221) (lf 140754333843470) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 792718202986954778) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 10403045515) (lf 3375473) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 117659824472116) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 127558584303704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958563) (lf 6936804524210208047140) (lf 958563) (lf 958563))) (node (node (lf 945853788618670227) (lf 1144013270325116980) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3959840787) (lf 981901279482298426) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721043) (lf 140753058758668) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056411) (lf 891809489551409200) (lf 2056411) (lf 2056411))) (node (node (lf 103364831690892) (lf 117656804851798) (lf 103364831690892) (lf 103364831690892)) (node (lf 66524279136297) (lf 1008922878454530124) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846489067610) (lf 7231862349700968775702) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3326223) (lf 1153035866970128452) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120685952419553286) (lf 1144037461258649696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551866527) (lf 1022407286104293408) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638249640) (lf 7231862355198526914592) (lf 15638249640) (lf 15638249640)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p36714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e36450878ca1f7051487d488b9152222c3485117a22e28641e38a08a22f0f241e58a788ec71d8c02a5105a20a1e4288ac8310f07228c3c15113a1fe1d7a5cdc7a5036d2dfe2bb857916fd2e66075810c97032e645cd857517011dae0a1811e82af055c3b55111889a12ca3f0c89b0fc1443e35f910d9136223644686909067224c419510b8f4244264508774a20f20cc882c8930f49440e43887f2a203208487fc8a30ed543f60a390fb81c201a287cc043095943de07180688ec71d8c080887d0f0d40f602a903d106943d64198893104543ce3bc87af91261eba878c0d900d143be0a480689f871bec7e144fb8446076a279c4f30d3213ea86ac6ff0ade15b431390d4a1db108420d84f0a1d705747e6c3d91f9943a6188830f08c9439e37e86df0cc61ce2872c6f907da216a825c6ff2095438e37d904aa1c303840e1482b913620aa835c4db0ad521d630c867120d621d286fc6590b121b5483e50dd81ca01a286dc7ff0fed21c64438870a0a31be41f69050916722cc3f687298dea1ca4344839ea1b33fec45250d78ce60b5416550d58d421cfa869c61f0c3610147dd50d1899e160c2b050cf81ca132a866c6d30cba1c9a865c62b0d5615c2864c42f0059431e11b8396a18b118c24850c388ce136c2b850c18e0242e41df8fc1061e0c4483c50bf87ba1c04360874b0e351e664508798a17b1e9c85dd03d00a942e6380863304aa095c7df47e78f4a224c3f347eb909e1faa288c4cf0a21429629e90a4a16f1c041fe873c8f8717bc2ff475b8eb61f0a85ac6590e4d21ee43d8618a1671b8439b48a78e0215b435783c08eab1d5445350b186124172832c6f708ba191c83250af8eb6229438450ad84a218d2855c70104a20ff4335873f0d460f02854c0b9095d429e0ae908ea14b136429150a38d361abc27a50a18e0209441fe866b07721a8c39f509b8ca2426a84fc52b09e9427612583d921370284148483b916a20ea396c6f50e5942662258fbca12f1b0438d4fe98e023fa242dc6d70e5520f637988b3116e1d6c3aa88a5107a425a3abc75710b5425e2b285630c121a04383509581ea049a849c3d905d5424636084f4a0ab1c041849054a11f1c0418483f7077542363a38fb2a117137426f802ca1131c041ff873e85df1c040b98fbe85d70bbc03282ea8a4f1ba408e83768a43149c3508520a10f198437a86d707e21ca2842c46f08d600b2841c6f50da6197439445e58b8e1792840c5cd0cca112c37285f8a0d3118c834507f8b9a1744109507d9f921c9a43bc75b10ea18623e6c619055221dc45487cc90871d5c421507b915220f283cc47308e200b2232c46908ca00b27fbcff7107941de1ed864f051941d62e785d10059206e443881aa0e722ec39350718ce641be45388a9110141b67e2887ea0b318fc82c86730f9641ae45a887ea0d3194480f506788ba1bd4832c8b70eaa20f4459875b114a15e438386810ac1418e32c90618dea1ca282fc0b904a20fec167505d8dd204741b8505ba08a22ca3e8c6af0a511d663ac87d090df226c437505984820b5c15443918722186282bc0dd05e141561fb83b8a0a70284149505185f60e7a827c24505f60e9a393c6f50e4d413625a8670a0971b0438b504982920e5a823c83b208b22d445247cf910e1f3a821c2110cce0852820c0410422199c802503f80aa1fa481ec87d0ec540ee18686b101f20dc215bc0410bd20adc1095039806601f424380a2867300c411481c703d90cbe197869b067140de3c1815791461e8a0aac157000e055281ac0c7035940ce18183b8a063047c37481209f7b1b9c7de502f8d461abc28f502d9c46089c718502b8bde40422f8c5cd0be218d2814c1c703d5409e11a85fea04b393c22a8e5a981330242288c0aa047394c2278e4e876f0afc1db9021839a096280fc701049618d280ec00b0855406e707821d1c05406610f8e0e850f00bc143848d014540460209010a02f01041168068a02b1024335840ca027089c1c347d58446002412f81db0faa0b82808c21500561132807c04300d1403613e82f2a017173437e86df0d611f563ea87ad91461eb2802c2292009402600481db0c8a077a803c1450385401602081c70429400e114822f1d012036450880ca00306f42dd4fff89b63f7637f8fdc9ffb018c2a341718cda12ca0b6c16d02e200b27fdc8b50fd93fe637a82fb0dae0e9c7ed87289fc33f842d34ff78eaa22da7fac11d03513fce222802c9fe31bd41f78661048a1cb47ed83a29fa7171435f86451fa53fbe08e85229fdb0c0c19b4feb83460ae40d04fe987760ef434d86230e3d3f9e3c888930ef13f9637486b09fc71bfc23385709fc33f144294fdf8dfe13847eec46d0ad515ce37f85729faf1af432483cb0e113f4637a8fdc8fdf1bd47eb875b114a3f443f78755116e3f76395872d0cfa18143844fd187421a0c7e84fdb916e3f6645487ee9faf1bd43f688b307421a243954fd585f20e7a7e9c1d90bb93f461d1860b0e113f3e37a883b107a1d6c3aa88a5116e1c1c30287269f9b092c1de481f8eea228440f457388da13842b94fcb8dea198412087291f93186445b8391915221da1c7c39100ce0e3a7e3c6b50c8e1c227e2c8b511653f0e360871e9f8315c435783be9f7f15c427384e900593ef62e68667041e17e27ddc6e30e7d3ee6031806705e5) (ReplayFast.packedGroup 6 0x181439351bf9f8a15843078726a37b449c2eb51bb9086158a8dcc52b0dd546de82d8708a36b072c0f451b38ca618d2864c305219213e21d0c70921b20e828d8c6630dbe17e42f991af845e180a8d6c4272357136427851a9845e0842818c0f52061469e83d8560a34b10ac4058054a3471adc2eb51a18dd6467e4148894a33b222c45b519b84a20b4a8ccc3790661465e03f80baa32b1d5444b519384660e528c8c0f50282047a8c7c1490a99463635b86eca317092c1df518990a220fa8c3c3d5077d461616782d1049e08528c1c2510771460626185bca2ff200c215517d8ea21dda8bdc3dd081145e63108716a2ef130c23184a8a2eb15d422e887ca1bf15d486f517385f20e9a8b8c57b22d3191c383515b8d6a43ee323857921f6411c383512d8cd242ca890c52f1f5944463268716a1f7133c2bc90df88ba1582868c23103e1419e07a811ea0b313842b550538c821c3a827c52f0dd5411612283a6a01b08e43004ff98cd21cda255c62709553fbe20d844c9fab1bcc8904fc18dea437a7dfc03d22d12e6600c9110916b0b5c82c48a98dfe3efa451c63b20cd22863808fc091370fb47fc48998b8e456a449c6e91fdd2246380912c911f1be47ea4889806e2e62413c5c7104d221e11b90fa910b1bd4822487d8dee434243dc65120a521ae1f5904e90b71bd442d486181ba40321d1c6f90745175e2e285d68bc3171c2f0410d806e0432087c037021d042e01b810a815300d405440a7806a029a056c035015902ae01a80aa83f700e40fd41fd807207f20fcc03903f1080601c820083ff00e40ff443d807610f221fc03b087d10ee01d843a888700ec221444180761102395c6f50e552066454881890bb22a44304765916a1d92414c8b510d5209645a8828802321f4008480790fa201a3dec87d0f791ec643e87b08edf21f43b747d990fa1f623bdc87d0ef5204e43e8824902321f44094805912620123ddc8930f751e4644987908f0b224c3c247ff912620423f1c7ff0fc51f263ff87c8905b2174416481d90ba207243cc88710f5218e443888490a3226c44c484f9136218a3fec7fd10a1211e3fe884690171ff440548398ffa20e240bc7fd102d1fee42787fa8ff3213c3fc47bf909e1efa3d9c84f0f651d4645187509007228c401479b91461e6a3a7c8a10e9d212645088488f6f22843db469191221a423b3c88f0d211d9644486908c3321e430c40558ece01523afc76500a91d763af80548ea71d7402a40118ea600423a8c75100211fde3fb87ff117e1cba8b7c6570bc7171c2f1439f8df20e7a1d3c6f9074d0e8637c83a0874b1be41d247078de61c1a387c6f30e1d1c36379870c9f8f1bcc7e3472f8dea1cba2b2c6f70ac915a637b85688ac31bdc2b045638dee158a2b3c6f70acd17662e285d88bb717142ed45dd8b8a17723b5c03f0ed54276328909c9f9b1c047e650eb8e0243aa85bc66b216d42ce37e90b2a06300fc81842b784560ada820c2292081410e0209042a12f1bec84b5077849641da82fc66d20bd425601f9094a0671c048195029845240a21dbc085076d40ae117902a850f037c1435003845a400a8b6c23b0c01084602082108427010410942158082085210cc04104311136021844c8e771bf439d47398dfa1ce239ec6fd0e791cde37e87368e7f1bf439f4fbb8dfa3eea10bc041042d07ae01881ea8adf1bfc2b7456d8dfe15b21e0c701078115ae37f856a8ae31bfc2b8506b8dfe41aa38dc6fb0e35074e2e881d2884b173c21245f98b9a17e2090c03f0241048e01f8122824f00fc0934125807e049205dc03d0175028e01780a2823f00fc08f45f78b9a17da2fac5cd0be917ce2e685f283d300c40f441f1806207c20f6c03103d907be01881ee886300cc2184435806610d2219c033086510de019843687731c041dc43bb8e020eea1dec70107790efe38083be9faf1bcc7eb471f8df61c7a38ec6fb0e391c6637d87188e2f1bec38b50c38dfe430a8a4c0312291432e37f90caa0ff010483f4cbd84c6097c65e474f8e9e00428b5c0cd01a238aa8b4c0bb0102459e0418634a2cb2dc452f82d71459458e22685cf08421ac28afc6b101fe457a8b0c4e309ca00b28afc62d0c56022483a515d8312060c03c80a2a2b719742f15159807a010416651578c8a0764133515586120fdc2935153808614828a8c5d10c5a07b41475111804a11bc888514f88de02d4044514d82920e328a5c463095d452602d801d03d9451e01f804106ed42be37990aea28b3f1442f51438b8e197c36d9142916709141f788b2a28707dc2f148b38cc21fb637988b28eb71d6c3f651418d761904384c6f30e111f1e44387c6a27f0de4197470b8de61c2a7eac2451fa944f61378634a08b133c2c4856291671c2482288b2a277162439350afa15e1fb289cc5150d6144de18986b0a26b1be412283eb073d44ce018830307aa0cda432c3210fbb219444387dca263218c44d87c48f9f1f3c3f9488d91361334446512f88b2444a3e5c8b50f95444e8898054a25b0ac415c83c0a25700cc27c512989b613e2893c88710c91dd601a88a10eea029a892c6fd0e020ae420748278cba17823b0c8930ec201523d4c827035e1ff43d45123936e0fbc4e151218d7619042e28335066607541e185d90e12447e431889b115544760a08068a237146c0d35119905e)) (q (ReplayFast.packedGroup 6 0x3548cb53a3807e00f40d453a188ce15ba9cfc3f91f754e7636b9060a73708cc0f853998a52050c2a653978b9a1b9491c53958ef61e7a91cc4d924714e4636a84cf27214e4e8db8726a72315dc7e7538f827e0482823d0470acd4e363349088a7171b3c2bb852f27131c1c8ca86eaa70f178437584390a56147a9c2c14102494e0e41488a4a70322b44318670a6ff112c372851ea2771b5489d537d8ec22e6a9bdc3190bb148ee380923aa6f3436c45f9060a6ef4cec2ec5375a6761baa9b9c307066d4dc68308611073d4dbe376936d90a2220a9b5c30907714da60ec8767224e17629b3c8790ecd4d969339060a6c7225c3764867a38e10d420d851e903b175c23f881d10cd4d8611a81f0a6bf0bdc3b2535d8dfa1b8c9adc3010d614d6632c863d097219c29abc243073d4d5622e8fc0a6a71d048715351838e08429a7c6590d964ca483051cf8d5e4c5c8e783bea69b130c862534b88ce11c42185199917622e489388510bb21bb40ea9198a6931a8c1985347a65e22ea9a2c85d11014d0e94288b8a683176499d86eca67f13e499ec4d90a954cee42e8896a37b46f444e5339828e4cde07181c2a66b3f1483048a38cb216144518726a6670c1c199533189b64802997c8630ce54cb635e83c70e114cae0b490c29fc713847f15329a0da19c2993d14303ee1f8e43987e3069d4c96090840502454c8e26580d90965076e18e81daa643048c98fc0f901ee1ac2972c4630cda4b923bfc8170efd4c7633382caa637050c28d8120a63303ac08144998932188424947a9819e1ea42605317861e09541df531582064c4e1c393118fd61e22987c44f082a0404971842aa61b00ac218530b8002023a984c78d02154c1e24e8635260b122421853038bd61464226530181d61d8a258c6230c661252255c4ab09614b3e331873e8f574b3c3d547738856202c3b952ff8c024bf6033854aa5f7018c2a5525180ce494297cc10b001a07e297bc6690c694bd69718100a5e7136c978c15f0ad94bbe2cc85951f554bb6233906aa29719a48a552eb8d261a8427a52e98cd6101c39e52e78c36189c24a52e58ca248aa94dc55325354b8e405878aa5c301c43ba50718c7641c23e8c6e9023a1f4429352df8dce199c10785f4a5bb1884319828ca5b7193c246c6c30e3d0dd6242848d0c690db61ba86a306d94b6611d8602a5af13b427786b0a5ab04ac0758101259a029a969c46309294b464388766a59f1edc0fd528981a64a22966c7850ef14b2e07d86b0a59303ac08052c7839607b2962c3c303091dc6028804d00a6076c3d987890ee2040c003808ca58301440268009001a4b02961d2ad03b50d4e1af83530d614b0604692bfa4a6040295ec0ed02014aee3bd884ca573130c21852b791124ad63c792b38f060402958c007011d4abe0fe87b70f554ab63d98788a5570d140e281fca53b01b494e52a9a1fe1dda953cb5b163e15ec5bc52578206495c08652a580da02a2951c04d00a6098c170529d814e4a743bb52a181e2054c08687910f394a7e2778432a53b43fc047529b80de02340a987990ed11ca637c868510f21fcc45d87288d0b1a143469299a0c24a5e7ed839e9fe74584936851f02323fca94ac23103d941c68388706a5271b141998337046607aa909c5770b0a484a948c12d24ee03c4947c7790f220432946c03300d14a2e88b8a8d145a0f1457b528980ee028a943c46323854a1642886eca3af16248eb450f8d9e14bc2c1850ea507181483052818b063c4293fc765112949f688f85d6a4f71a241cf52798186030470d527780e2029a93ac0cf018a3452892c0d7057244947df527386ae0492938c35702820e52937c7fd0f2d49b68b08522a4d703fc0165269849218d2933c851117149960e281daa4c709e40f552618e020c247f2525f8d360efa927c309249d497609f8124a4b7199410685f8a4b3040c92bc7830f1d495618e8caca44b094491252538ede1e1a928c06305e1493e1fa924d84a20f02925c6cb0e5549261078376a48f03d409052458d0e183c2b0434d85ee0d32921c24b07b20ee2920c6e307f21ce291fc629078148f63278718a4770c2435852398d8a1ac291bc6650dca112c2f9523583b21afc2ec52338c2e0e9a918c3c7111d48be366910ca45b091c167522b848e18d2914c0c70125489e0ec8320947319043248a38a44b0f54819521587aa4852911c3af0d614886383905b0e55487e37286b0a43b130c23191c98cca472290dc6130ac1486635e864907961c3a90bc5c70db6443290ac3030775484e41e872aa4231b1427b520f84ae0ef2906c765114942f685e81aca417019c2a652098c660a42903c143024948161168216a407051c2a652018d8a13d28ffc43109e547f626c84f4a3f7411c2b251f98d8a0cca8fbc145072947d621784f0a3e7018c26551f186060cca8c5c3d9231547be1428634a3db04fc08f51eb80c615328f4c1692181479e23391c2a3cb193c8f1c3e50e3d47863368634a3bf0de437751dd828e152a8edc651014212628ecc843117a1caa8ebc6cb0d6a3f3a8eac8b70eaa1c1a8e9c6410d761c1a7f4c3dd1fd147461259032a39f095c84551cd83ca0a328e5c4670ad5472622584a8a38f107c21a51c58dbe198c39b51c38ca2028424a4fcf9f9e1584304860f0e0e416c39351c190aa214c3aa8fc50e0e) (q (ReplayFast.packedGroup 6 0x3b1498f81c5063a1acc08192c30f021e1c76c91090f6e1d3c3d880ad03fa105ca0a82a705460cf42e99366801f330c76f800f1db60a54a4c80e902021e2c41c853b1dc6164c7704cc3801e4a7c76d42959dca00a4a108d8f01f203dc9818edd009a526407a8dd929620194a4980e9004208bc11a823b1d2e39d4762831d253e3b7c08187870ede1ec4932941504b60a54a44845719863b64959c48b01454a7ea108d8f2962019ca56400fa842363ca588067005230c461a800f08a6113c76f8ed9253e516428e931e801f52c40078ed79d2e08bc772400fa9823b14a4c94211b1e03d46ec94b11dca08d473a942329623b9411a8e75038a5304762800f1a5a019401092b3017619b414b8439292600a46188c350f0220343db843b03f210541a08ed91dae10c41618463260e12a2959d4211b1e0644a1094b51b1d003ea4c80e9297e003c959843aa97f00eca4c94211b1e03d46ec94b1292652fc21d84151dca3b6411a823b1cea3b1418e92c321761e1ca1152c3a93252c4032949301d2008406280bf1dba330c24580a30206096c96154bfa93203a4959d2b3101d5266a588135297e3b12a10d421296213f403394992993516476f52cba882113207ec0fd25955266a4c9420a98f11eca61c06d298553162508528a98702fc04754c1a96252fe11d8ee4a84304aca1054bd882a520aa10d4b101d222243c787831dca08d411d8e7528423b12a5dc5950aa6162aa5cc45521754b860d792e10f414f769ee808ea60711447728edb186230d422a84591db23b7c94f93030d614a7623d929ca96f11d4a4454b581ea060aa4bd4971db552ce1629196a963180c77254af8f4e06ba3b9c4790ee65232a2cd4590a9152b628d9459276552ae03692d4852b11d421484311db10a2e1458623052952a60a3942e8bd317a430053b5a76a14eaa53c5ef042952960a48394a9470524a2a54a1882a10eaa4fc5070a75527618a8102a93705242a454998a0e3b8a984d3090359525e2818ee2a927524c7725495a8d6040aa49c21b0c0552460148413024213f421d548f883610d295dc0c50b2a154c05392bb0b1952360658479011d522e065847b291301bc04754878266519aa42c6e127ed006e41188210ffe43fc00d948388a210eaa40c55313e551fe11d8068a8fb136c2b8547b828e03540e147958fd61e52a00c0bf08fa4a7295ac12b256a5002a3cc0bf253951de116838ca8eb188425954738316491aa38c06d017e029aa37d31f024151b6080946b8f061e8c0d65459a8b2152aa34c7a3036d519e0759412a0ab092c82a545f832e50caa2cd4591c2a517c0678edd0b5e3b9aa30c35906a21ac2a2fd4591c2a517c2c89461035d519611a900ea8c71dd43d054618f461e0c3d091090a7a516470a945f0a860404a1f80e9000e03ac6ec80a71b1e34b40cb8120a8a343fc4019450a8bf51640998e14a8bb1b8c39d48d589b615b2469c8d511a601a2a2dc6690e7951662d98ee6a8af143495b545584760e5aa29c5b10a95514623e842b0037002c0474015802a006c034432d83960c4a009c013003201a2192c32d064a1ac2a27c45109814c4609a831b20264c44083544d88fa023aa25c0630a9613642a65449883a10c2a23c88b10da1792a22c32503d9510e7f794418cca17d2a1fc133257901f603d807d0c6950f60db87a30f4a1e0c3b08003020150ee15280a8a75f08a49d75439826e11643b154378336465aa1ac27f05d550ce0a19246a8631364294542f805e036c034542d893a128c31a542b8b5e132aa14c44f082a10ec21594279006203a9fbc6690e7d4b6e255846309524b9c5cac66d27ed2e0635a870896ff0f8496d4b7d96fe2e045ca857b16f92dfe5bf8b80a78719a49e1873c894f12942538634857b0ac415e8634a61f03b498754258a120432a11c0ed28430c74081541f8b42441e0d791070a7550763af941b8fd60e1aa0cc0ed222b04dc08091150a75505e07a876aa82b08740e281dea56f04ac07592b6a82706bc81b8100a823115c85d540f80e202a2a06c6c303d9502e03f9074a52303049485409807a015c16982f09893276c4e183ed137d308657683ed157d30766108c1d063e31225ebc0c117ad501e09b8c0ca3c7193c34b91e2a80b0c6c09a8102a80704aca00c0eb02154ffe636845518f14ff618f9264a7f71e1c08053f981a64fde03b80baa7eb00c40178292a7e701bc04653f18ba24a52610c31b063a30829f7c337071d4fb606b82b905e14db69b68672a7d7310410f8c2ca7d31e4c08653e790f21fcc1d253e580ca018c1cb53e38c724d3a9f0c1310a0e446608691190a754f7e88480a8a7bb055c0d75309a6121e829edc5d1278d4f66096810ca7af17449eac23503d94f4e2c184cf0ac54f4687f808ca79f15c45a553cd984a0c7462753cb81be122c26553c9829201a411b8233051d4f1e11981eca78b301418e8bfea787066c259416784760e320b1c16702c600b29e0c6691f754efe32c86cb20c103ee04380fb02e940f681e853aa77b186c31182cea777073c18953b98286146c0914d29807234a401d8d491ab21f0e11787c2a76f106c21953b5900e20d29d9c1430a3615229d8c46d095d4ebe0e381e8a75b1b0488845f7845608e42fb450f899e143a1dcc30f04aa0ee29d5c5f9235217ca9d4c65105254e9e06d8494a74b) (ReplayFast.packedGroup 6 0x4ea49fa81e7099156363108633052555de2319576ab17124c2545589806200bc14555878cd6100c7dd4b8b8c7a18e45c5558589864b4aac1c02902e9560607e8174a44b0fec912557f81ba028a0ffc0f503fd55f60508188a3a30f4c8e8519f83ee467aabdc06500c60e52abccdd71da2154c7675577898612baabac251077955ce2b6856f0d5e18cc1df5571878218a4319873f0d4215c2ab7c487091e18d2ab6c3fd249955ae4318676a68318e49a055698c7253f49a28672aacf1d9442f556588c642a2ab1c61b0c4e1242ab0c23707294d36326934c9b1f363c1df4c358cb619ca1fac3f51869557e20e8434aabb0fec819555b808611240165559861241748aa822d0425555e3138570aaab40a416582d3046254f2aa9c82910fd55460a18120a4931b9c924551daa3a15aaaa7c03f007a069a275c0e505e5108e21184eaaa9b05cc453c8a70c6615baaa5d02f2a931dac294554782ba0ef2aa2c15d07754dae9b586291f75467e36686570bc6467c3765543893212540198464aa8311ec00d553f872a0cd2a9ec0d705e554ee0ae9536aa7302e40d2524f82ba493aa9bc30907ee0f02854c66d215154d612883fb0781469e89d84cf0b12469c45b53498d264d228e6c249239954ce89388630bb2097c339553182820482a97c20f0dce0dbc1bc86eca0670944819552d816212aaa95c24f0412074aa94c61120c1549e32086bb0bb141e6357830720f215c2274c4e702c615b42b784e908e600b2273c4e708e215aaa92c4670142548e3288496aa4300c4030805f072a0cba8fdc45d0af247ec8e953efa7de0cc2a8fc02d008653caa8ec6ab0c69546e0ae95198606462a264c4c900d1545e31c912710c653f423b8670aa2b5454357856aaa2b15bc2b5869909ce0cc40f28162851b092c14654eda6864efa9f3c6f927cd4d1e32c8639268e4efa920d2410c5253b286bc667041e435a943c4c3250d544e35f950ea39713848e552958ca24ea494a8290a6df4dbc339533b8c8a1afca87933b246946de8db9060aa2318ec35e86cb277e22ec45c88b7224e21443aa85d90dda0c643845231a65a4364918535785f20f149ab550f86fa1b4437654478b8e511aa1ec133287953c637a94f0a9df18bca7751d58c764752a74c63b29d13b9622b8ee4a8370894a0d541f8276507a00dc0cb0035502602d9408aa1b00ec85d550b8266504a98ac1352629458e0219162a6f31b5c9bc52bb80e24aea2e9c6cb0ba54a76062929ca8a3031ca2855098b2e521aa83c12d035d4c9e36d93268d0b183434251518c3a454245ac65b116953d617d94f4a9e7198ca79539d8cb24e72a69c45329a5530609a94c0a03f00fc80f4e7587ca39d2a11c135284554160629276aa07031405345e9845e17a2a12c13128494ff610e93fcaa0304cc08041db844a076aa7fc6cd2319536e06e94daa9b3050ca6c448d87c612326ecc3d71bb1514e0a39452a88b08cca2254a7845e529a932c21d24c953f631c91a2a4b71b9c92d53df817e4a92931c23124c549e60629278a4eb034493a5273828249ca51cc63b147122663698898911304ac44448278da6209a435c6f910d5218611b88608fa74f7c3e94b9581a62e529a8c22926a134a601a8d28a9f710149e052cf8dbe4b3aa7cc64d1f8541060e39040a05300c481454f78cda02e4169537987da4de482854f584860fb41cf54f38dbe4eaaa78c5c71f92420aa77c0fd010e05d2a76c3f926d547568ea939ca5870c1c96154eb88ca43a40b083bea9d346dc9ce54e787ca1c72a72d0db11621c2aa71c1bb037201a2a70c6050c164a62a6fc6e70bf143be11b90eea9bb10c401280a2a9b708c413c82f2a9b3147409154d788b203443a954d58c9a1c7aa69c503087507760e281dc858f094c1639166a9a3188425754cf8cda12b2a66c0ed026e0402002c8050ec2001421554cb81ae465a40fc81f0981532631486330965055e0ab90348ee34b043b854c1863a041a3bac1af28261e840038774a97f46c42fd54b58c3618a414654b18066037c2458069295b007c21854998fb21e9aa4bc1d104b1524e11a8602a8c7122421b52b381be4acaa2cc23921b9508604380850c694ed624d8634a60f038c2655303853e503a961c30500594ad61308770a53f08e430150f7a8c606ba80fc13f21ed3b969da842a9dc70c1418390849dc3462c80f8edf82ca058483a4edb857a035c7df4ed9a0de19da76bc0c117350b46884878d014e001c08542c985a218a41644ec587ee485274bc5c70cae21da73ad2430c9e1a6c38f4dd9a0661b0c6c7c6230e3d34b645f872c998704fc09084e90ad5124e9db8492986b0c248c14c338b9e10ca618c6390bad226e34d83708bd718ec99645d38d6a4e4a126c24d01111416122889a89ff186c39f42a782a61e643c042a381d64ad214ac18f0add081e09592c88037006ca2741ff82820d5c08f400fa962019c00784fd299207fc22982951db507fe007949703fe52c4a4c949301d21d8c01c8ed683ff52c4014800f09fa11342ef94992842363c0338065292603a401082a31dba033c0628e151a5a064409280bb0676081c08082971d2e1e043db81fe85471284696800f1dc6141427f8ee5005250846c780f51bb201c402294b1001e13f422685df2932524c0748c33185e30c461a822f046a08ec2f58e971cea)))) (q (q (ReplayFast.packedGroup 6 0x1ad4270498d8d725a1a342c58521bd05b60b686850d725a320b6c6850d721acc1e186d105f64a6437d824329ea4de486d86590cba22fc8728a9d0b222d9c2c3858502da3ffc5508ba114de263c4c6968f13e905b654d896b12da2e444f4816d172d2a761e194f521b622fc872824326f2197432c86850d720f8c54e47ab838a1eac0ef4aa996ce2d545a4858912662cea54eca9b15522a8c7ff8aa10b122a74499c4d92d211a4605c82cc8d0b0f0c1f682fb0da21a444288685099a5a2c360893306fa5a22499d68d2d160f0c36883ed05f61a14121893326f2196432e9685099a2d9c5a484cf16765a4629e937ead1b0f8c1f28a0892670f0c12194f526f2436c32e88bf21ca5a344998a830b0a2a02499d0e52d160f0c17d86d125321bec49985870b0a294c5a389cd126224b4b478b3292675a2c1e186d107da0bec34292990df62d0c4998a5516a624dc2678b35139e5a3e9cb844b01723b8c0b8568d87865a1636883ed05f65a14342568b87860fb417d86d10d222144a8783e314f95a2684f86eead0f0f0c36883ed05f61a44428950ead0b13347ee56838f1a4f62a70c44b0a5145e62b6856f0d3245e2828c0d10eb9138617d83ed29c21c242709050ad03091c166567f80ca018c1c9427b84da09ec31a475b8eb609a2a94d529074d4b462e392d1228559f6310856eacf71f5c17045058cc21412b3cc15b01660692aebc6eb0ce214acaeb5677884e595a1a6c37d069959d61ee874cace715acb38c6a10e6d4146a7091b689c322943088ffb20a105b637f816d09c159be1229334a45719b491544e18b9a1382b32d6650e2d59b617d83a6ac9f1e840d85335873e43643874c178366305a306d64f0c0e183499a8706a9d31964a74566b8c761c1a906c5c5241a474ab34c4450849599e019802f092d58f61f8960c836705340a781b2a43f58f49df416dacba0c1483c844902d91386270921eaccb1a642b5566391721cbab30c22f059102be03280af230906ce00881b2a43722ac452910d1076486a0d9c7a7036306c402481b2acbf4c7c093565d8dca1384294851f0227044c2a6565b90d6440c8a156598282048a8eac65923a9595e9ba94fcacab0f74ab9554784a20f74aa35653845e085ab28c1f72b85593e379888b221a22dc4559282ac9b1b2c85a4ff79fee44eab25c659227559261f493be991b17342fd8c8cac8f18e416b9235226344c48ab529987de19841229298862f176418b86ec946718fc31e8a32ac8b02e43369643a15218cc16753698d961bd42e29368a6c70de49b15641874a58fe7fd885e8e331b0c1f18718ac7b22dc7ec9356ac7702e40d356398c520a42b1bc6610ba558d6104836ea5074a0c38351b9a3724dfab19c65d0bc927be2c489eeac631d347fc488f878e223ab17c74d225958b617c920d265958ae31c8878ac531d3487356278306062403c8174ac4b030c98155af861656bab11c15f0ae549be937858aac431b84358561fac0e405485955d583865752ab9c1692ae558760b483bf0c6615c2b0dc031066d586622586e50cca4eaaa78c65d29e1585e45791688f9b171c32f81f70f9958563a5871aac2705e40d34ff588023fd2b08c1732a691a1637a8684ac1f0f7485356018df23f64b0048858b124764442560d8cc24182b05c4012a5d4e860b493a0ac13196431d91b6a66b4cd445253718d360bd438f83c3073d1a463f893708d0b1a14348910d21b64dc645c93708d0b185434242ad814a0ab2a72c3d507e9223ea72888e9d8b057476242e984560ba2856c6fd0cd642b2b03c6e10e75581632683dd0e39580e0b490b8aae30ffc0b99570ac031a3444555f78dc24222a75c30307aa57da770c3df0606092c770887b03ca53aaaffc4051f754966075812b24b157f61ee83f4ab1b563424b55fb828e070aafcd5a70a9957de1fe9182a6bf1b449af55f58cc617ca915c64f23c648aaaf9c4b5095557c637095e890b3218c42c55ef8cb619daaf6c6e10a3d57ae1ff90eaabd319ac203873eabcf02740c4536d8cb64db2af2c1d5065d11fe40d847eabc7046c27280fea45f171c91755e18f0a208a208c15d0821577e03285fea42b057490a55dd898616e286bc40121ad41e61829078abb7057cada55d9a5861ac2346c6150d1a0e7aaebc4b50b7157560178180a30f0c0c8c355d38cda12baab2c4c32ac9574612883bd87f60ef2ae7c3fb2a711ef63de87a6ab9b010402185f8ab9718cc14755c98cae19caae3c79b02a1571622e8480a203440426051e987b247a2ae1c6570d9a178aae0d10b035d56fe09687a8a7bb01bc06393dca4b3496408555bd81da040aaddd037035d56e636686eca47f0c241fc923f273d4dae1fc936aab6f0fa496755958b8e5652a95c30b2a5556d6236856ea26f00a40159136ab671004924509b87be0284258909aab63138435855af861a00b2a8ec66d08da13a4127951cab5b083c1b755ab8c9a12321aac355059d56a633684a8ab4f019c30155a5884e12d424855a38c7e07649a085d90d122192ad0d4fd268b4d14338559f880254e2acec15f2741566e11682c8ab334a240c046138c264432acbc6030be9565636c910ca6db18e49b69512ab274ecc255557d83e60de41b750d582be4352264c0a12afa1322ac8c6630dbe17d2ac7c6692aed55f61ef81bf2af91326328862925ce) (ReplayFast.packedGroup 6 0x22aa908d3630d6a05b417d86f90da22cc45b9863b2cca28bc1e48709115a22ac8938b6510a21714a7e968b221a109c29584cd242159969b1816d16e62cc436283df16ca59dc1bc9665066559de36286b50da24d040ea83372ccb1abcb32536382da4d8cb5e8b6502da58f436886b72d6a4d0451781d9151d4d8e0b68b652d321b140b682fb0df21b442e286b716f22dcc1f19677099a1abc445936306655af6b4c816d2d462de2942d28511555aee1e38a8eaccb05b436886c50d6a59dc5b947ab843a1eaa9c8c585272158ce3699632971718ec5c552358c8a48d2a22c7412cc943960e5944491430f740b483bf0d36439445051998d6e4662864c69b21915ae60de8a9aad6f019426556b582da2dcab58c0650c05120622e857509012196322923503b22192b51c3e52d3b193c7e1569982da2cc2b3bd20109f214acb3b56738d82136429e84f4a2072dfc8819650accb59cc38b96650d26189c39b56738c361884b3956978c3642cab48c3eb136d58f61be8a8ea2f3057c8bc54e78c9e539aafac6df2be9181e303932caa4b1d044ec55158e6e405439d54e1839a086292bc6630dbe4d442fa521387c65a6289ac6110ce1446605c8170a1cb188438f4c118cae19c25ced1d32706450a5cbca4d05ae286a5c8c37d14752dfe17d913495531d3cb278c1093d3171493f968a92db052ca9c496b82be068232ac0eb24ad1776122839e86ff1b94a70416d8bba0fb4368816d20c21954b1e908321ca4efc554837f172e2e744f4896d14ca25ac2c480b917221b9422592370bf212ac259822f0416131c23780690a823fca1bfc37f155317741f6816d21ca4efc4facb550b0a2d2233fcb250b0a2c8a30ac6c12c2917760b683ed277e176e7ff8b2a8703447c383437f8b220fb40b6908321ca4efc7ff8aa882db176c35b867f0d660e041bf88bb02da53545938a25162e2d7c32c8fff2d2a11745a245db86fe176c1c0816d07da1b4417d8615091a18dc2ee8a1d164e5a4459545dd916e3f6437c85dd144a090c1d3814b030606f44e846158bb60dfc361816d0e4258522edc38106fe22dc7ec88bb224e22e41f686d105f6176c36086f90c2a5a5c51493571511185651293571509176e50e935714f90e061bf8b7f070222e442885da8c1b1a647ee45db94fa544c593438186fe193c0b68fc286ff05b436882fb0732176c4fa969d06fe445c50e86f92d6228921bfc60d0bb61ad417d86d107da22e43f0838106fe2c9c32096a52d462caa1bfcb232a4a2c3c35a82fb0da20fb445c87e1070222dc3aa9171164e0dfc595460d8bb61ad445b8fd9117205b41f686d105f61be488c860d2a2a5ac458b80a1030e052c90983a716a2185486f910d099e2cdaa8ac2fb0da20fb435a89f5078e22e43f08381150a1904b5296a3151144662ed86b5117221440b686d105f61be488c86c52d622d1449c893b09b64cc427c852b0dde4d2c1bc9514ad631ad432085dca233176c4fa83c705f61b441f688b90fc20e0445b8755150a474c544911906fd5ab626d84f48bb7176c5975233837a060a84fc41b0861176e84f96ad116e05b41f682fb167e133c2c485db16b248cc0a58183037a2762919cfd920f648ca2edd09f167e5ad4362816d0da214bcb58837906662d8c35785daad6b0cec1c7909f2d5a22e436882fb0df22cfc54684cf0b120df435c8c4d2219427e597909f2d6a2d6486f8a8cad6b5a1445c56b38a7620c4b57c783040d427eb5784d9213e2d8c2edc8b910a222ec893816d0d6e176a84fd6af0d8a1364368909f2d6322e442886ef0d6e2d8ab57c7210b221d1cb56858506760e3c546837d1e895ab65a68fff165d5aae25c863d0ced5aa632c86708bb70de4af296a90a56176c2139210ad531b4437545dd8d8a171445d88b9224e214488684cd240213e429584270bb94a0e44b88950eaa3f1494156a7a93206b22eec5dd0dde075489f552588ce5494219841f0ad55a962c28577244144669df88b910a24f8c2cf968a908b04c488c4381807200dc1a7437f8d6a47549df88b910a222ec89386590da24d1ca7693e329fa5a2ca8b80d107020dfca0888450af95a8e1f693bf1172214445d91270da20bec37c85c50d6e4d1ca7693e329fa5a2c88680d107020dfc22b84cf207948ce9198568ad43071c9ea5529886213e2306c6470af248848b4860d0ab622947e28ffb2a515a7eb4d845b0ad55a761e489f4ad2f2144b4b56918d6e0fb49df88b71fb222ec32c863f2d215a6e37c8661048a21e2b4cc6c30e355a5e2e286b7111a5a3ab4ac6f9048618fc43c5693896e12ec81e5691aa6653d2b47d4fd2d16109cb46c52b09e15a2e35b86eaa4571bec91556898d6e54cab43d2892afe11bc2574a6f884e13e24c6c53d0b6d05b61e1816d13ea29bc4c68a9c8d2319b43484a9d953a2a325cfd2fb207129be1e18a6f13ea16440b6824329ea4de486d865d117e43942c38585173e2d32b42c8512a1f1ae4a87565d8a5e169a5cfc46d20d62e7c5c989eb08965972537c3c314de05b44fa8b5894df5a14b438a6f1ffe0f0c4fa816d0732096ca7a83e721b622fc87290df169a162459f5687878627d40b68a9cad0b0f0c4fa898d02da2a3286fc4d90a7a48025d0d0db117e1fd442184cf0b121cbc550c60f0ad12a761ef8a2c953714f42dd4a6f82da0f0c59789f58da2)) (q (ReplayFast.packedGroup 6 0x5bdc2aa86c515ce5bd419596e92b5a1b14359869315fa57a44e44afd949e272432086f30b8a53ec5958ab90cb61b445ce91d3228215e41e48afc973b0bec12288ad1156229443c910d1ff6157c4354afd961e4a1c50e48b5a1b24502361d1c52dd91556b0e86c306560f5497883f92a420fa4b7495ad22fe5bd432086f329d6171436286b31646293c55c865b0da22e742bc8b0f15fa287412082d7116a19cc9b7888311020cf41c8855522192e76b74832b23f64bc41fc86c515721b448bf94eb149e1cd4ad696f507aa1acc34991d322862e744558a1d16522144acb913f0dd94bc6b71832aa3f70cac8dcc6931ff12bf61ea84c9213a016c02b82f08d875bd457e832b2dd256b436186c50d6619043a68b25271644b4590504f8d9e413a195c6c506562cc28d0c6cd270d0ba606b82b505d12e068ca8b80a287196c16b9070a09b41348544acf87de0fc455649b9aa4e0e1a195d6e90d9656b42e286c50d3247ecb7a864106562b3c8a189b90cc20fbc830969f1175450e19586c52c3a2b9a567d2f106571b14591969b159e5ba419586cb0d8a1acc34c86930b12450c08e852306fe5bbc2958b290872468441351438d8a2c8257ec6c516452b3e36296e92a661b1455c93e30c1a5ba4b7a95ad0c8247ec19586cb0b8a1b1434d83f1210e22ec45c88b710e221443aa914323a65be457f8acf0b1246e457e56f98e422c8c2a884111f9628729f1d1fb0d8a293a8fdc29706561b148fd93e306762c8c2c496f913914f8eb7486c527c654ce0b68ab8a7c71b14573922513912b3e567816d15e147ee36292f1139129968d785f8882f5594527432bad360cacb7d95ad2dea1904b7486c5062a1acc53285d323f64f8c1e48b2b149e0fbc20b53e38d961c9c45d86410ba60f0c490892516562b9c2649533143947eeb7496f50d8a5a6c19596fb14ca56b432085d30786557457396e90d961c9c45c88512d361b140b68ab923f610049f18b2894cb559453256fbadd25bd4ad686c52df6474c4528fc52c9a2caab7dd6f50d8a1a64b7d85772ded5bee3628b24adf3293c55c8921124a0dc4590426784d603241335527844a549ab08d6110b5a03340638268ac2303440658268ac1755945295221a44216bc2d88e6ea4433e8c2d98e58a3f71acc34d960aa37f569c2a448b3907646fa195c6c30d8a2cbc30696e92b5a1904b08969b0d961b14359832b15722c3c490892515ce2c8c2bc91fb22b648841cd8b2106e222ca195d6e92c225a6c36586c515722c3c59183f720ca4f8c1958a650e4d5846b7486c502da2b9cb0896f52d3656b4362869b161e2c8c8fd90650296421ca9a8a4eac235ba4b7a95ad02da5a6c362869b15ce249419d961102e65be44528fc5210e293ab7cd141078654848605517aa2e469ab3dc44509514f8e86693e3117155f65288fdf14a54f8e428886f2dd256b434d8693113255f4a7f45c18a5612d42e047e7827206dc3f38386882f1b2c39588bb224e1904910816d0b8a499c9a394ed27c6545ca7e813d044e034422c8005082e59eab7bcfdd164522ce32088b3149d299632c866114c95a6e36289c886571b1434d918315720cac59452678d965934933968aa2ff1b145954417ad360e1c20b917f0fc95bd636286c3165d49ee1bf844b2392496c08d90848c231cb4395861124f55bce16a82ceade31b5c39756ef8d321a4c29447e98f621fa2aa4c6990d26552428f56ed8bf63edab75c6590e595ba63628b2cac631b0c3499630adcf03b4b72c13329294bc634c92f089c31b5c27055ad8d8a2c9a8dcc6b30d3246e2264c65109910cae1958ee0ab2f4d440f395969dc31a6c34995ac89931324770561d8d361a641ea961ca7131b3431d9388a70718ecae193830e0d58ce0f99632a6871b2c9a1964cadc71a4c9fb56e1910621bcae14fe1ac9a12e47f056df8cd212a2b6ec44d09515b6e36084f8adb35a342d356d7884e13c2ac0d4212b015b5607082f2ada7494c10356d181ea01fc0ba56cf8cb2469ab66c46d22315b2e2d384392be55b262c18fa6ac871b5485a50c382be430a936c40528b9221e2c490fa8a4f15dc8e94371823a1ba433680b908023fd40d396430a4e082410296c724da148c04286af059e221c1b856c7828e01a2293c4010fa2149ca7b844504a656bab21c0b90cda038c0709642ad8b14f426c8892ad871d0488856c188d6113297cc7910f764be2b5fc033007a035c87756bd8182541c885940ead3b0f641de51bda37a53fab1ec3db2d39580e21384f2abcb1464255559981ba0bca953c3dd29f1490e9218b790bd62be436883dd16ca1adc59892a70d825a8c5178b73268207540ec8fed151d2286b0188a0a65756640d243bd84a205741de52a786f247c4b1e52438bd62be4af292a724862d3c2bc8b1f250e17ac57c8b310da228bc5b2932b2a4e48d40ea8a8f07aa0c0c3628336a6571ad44279127115622747eb86ed151e0de48f852a78e062d6c9538577169e4cac598524382d256d2208d2430822462ab32c0cb287147c61ea86c523e1579635a95e52cca1c1aaf2c6b50bd62be436888ad1156449c428950f0dda2a3c1bc83d516ca5794a9351e184a24782b0bc8432c2d5ad6a93911f23a55a6681b8106acef0f8c84b56658c822d929b1c4f309ba10c2908c45d10f117ae0b6936324222a3c5b985eb2d0a) (q (ReplayFast.packedGroup 6 0x18ac30e85d1045e08d46008bff278a00e48ec8c0d092a01dc01680e902061e1c3c490bb283630241a296fb17c547662959754983300f4019862b0c3a173c0a4843127b612525eecbc517ba30625dbd7572e0a47645db8c030192173c218847522da301409a80930eda1e14083831527ae4f128ecc5d104b64764b8053a7886218ac30e80e3274d53162e885cf007a01dcbb74bdd98da5d9cbb685b101c6051ca2981c317ba1a7c355819129895db6bad80330c561874bb68494aedf5da4016576d8c4a18ac35586ad0ba2173c5ee803d00ee00b40bb976b81fe5bec25457698d561ab40c8818d01fd5d9ebaa8c6caecb196cad0c6392b415d861a282a2aebb04ac32a5723ae46070a5e2cc6d0b9e5d845e2843108ea5d94bab9479176d2f1663685cf2eca5d5c21884752eba51e45e2575d8b9e10c4619975701c6029401984c32eba457e021869f0d561ab4352869709ea5bec8af575d80865d74b91c1592e455d960529750aec71dbca61530182564c023bec7bf0ef95d860529760a543154c28692a0aec310e4bafc6250c5612ca81fc13f207d5d7635586970386051c27a575b8b9e10c2bacc79128495d5e2e78c7087031aec3208380a8e704fca395045807e03d482257558d56173c34b84f508655d4e954808caea318ac31284aeae9f4e540a9574d8f1a593aba5c39b079d27764ee89eb0af22792ba4c03f00861492b89c78d2e255d1e2cb9506ae8b17342e7844cae87030c150940eae830a0c0f750458ba2173c0179044a0ff08ac15a907eae7f03340d6573d80de0324046573b912e1baab9cc7a30f065302b9bc2b9286d5cd63c1943eae6703a4a80573188f6024ab97c31f02055c96315861d04fa5c92b96c1412ac15cae0c881c2ae53065c8cb5727819e06ba828c45920a14be605592f90ef131b68658c6cae4b1244944572382b641d2b90cb4503b22882b8fc1392d4f0334b5382e097a703040668bd2ae3b00f402082d2ae3719cc83792aeae33313c1a08c2cae2f02a4b8ad1092e271e840d65711adfa2dcab87c4f518651c6638c970aae1b08dc275570ba3f62dda1dfc62d0d5a0efab84c195200d5c1e0c98522ac7f48d4b1f9356ae0b08e49ce570396f25aec57c516d8b9a45b2b80cbb7180609845ff4b8197021bb2935c6ab0c5a1ab430e85d10b9e0a3c04b817b24d55bfe0328067038531c6245843098df31c42d18c6eadf717342e7851b08993b7e070903e877f3b7c1df56f9863a4c520b1c5d10b9e058a1c0c3810bad5bd630e86970e2d4f6e06980688e331c641bc8b730b9a17449ed838b0bf65be45bb91e303d630948f18a2f0b9a2db43668b650d6e195c31c936f04be0f8c63253db8e325bec54793db16ca173451781d90bf63092b6bc61d0d2e05f438f50cb8b9a17ea38cc5cd0bf61c6281fc19303851c666468b730e325bec19d86ab0b9a1a5c8658b65189e309463f96d718822cc42788427027a089431c8b6d12a628bc5bb865705be0764ad0838708b240fab6bc2d50b9a2dcc8658b650d561a5c5b68b770cae55a4b6b8b30a1971d2c2c896fb0e320cec312862b0b6616bc86596f5095d432e6098b65189e309463c8c41044e033c51781d90fcd058e0b190caadfb298416b8a2eadeb5bd417547198ba21c640f796fba3c65be63a28c8cadeb1a7c35682b9056a0dba38cc6ad0d2e0ccc30e96f50e321ab434b8b651faa2de2b7ac3e30e895bb60039500a81703d4a0556e98cca112ca6f56478482591ab71c0c72d3f04cc0d651d79d8a475a942d285255d5a6e52982d7144149867358f9f0b3a3eca746cf0d1d1a098467751558c365342858c4d90d8249827ccc5a11f313b1602f915507ee42c41168ec5072d54de26c9090a3af0fdc3748309228e0574a9a95369fcb56bc7f25169899e475a323c6470d6a4e048b456678d261a64b0a54758c3651d2b18c4c309554e2635a9388ac5719a423184b2ac3b198c36f95ccaab3113488c546580625192006c103001a077aa9bc11d07ee54dc12a82572ab245841bf5615807e010c294554b8d46552aaecc4c3093145f68be80a6aae31ba418586b08d8b05ccab886a30d5e1b12490c921124a01a287bc06d21ed4ed624f93b4aba718cc3119666ab8b118c2179668ab63193c38f55ad8332505a3f1c8bb224e48d22f2c7e30bc90aa632f82a8ab1b0f2412183ef2a8f19843f64ba18daa2e8292fc3fb2a8d0f6e32783db0496497c38f55578af245a2a9fc36f03320dcaa13d427087d54ce35e90faaa4f118cae9533585f21af499a46838d061c22239c32b0dfe18ac23995d88e5f1b4c3974b9f973e06029ddc5cd0dca112c332837f0d6217e408e931f277553ae23780b509654f8e2e2962aa15f42bc1d2539d8b9a17fa9c3c6470af2571294bc3e32c291fb63f693870d064a5a9c3d0610cfa1fb2978c3ed27394abe31d87088f9f5a8c3a642a987d62dfc0fb87cf0551476611a81ea84ab0c3c12a83c08ac715942b1860f0d0e1cba550cfc51076133c2c48aa122753f3e26785890daa3f3a822c07900591fde8ec85648d1f1bfcad844678d1e1a1c1f787f720890a562338294a4870cac0188334a3f7490c565517f86560184018805f2a7d450e86c85dca27f1d348e24b9d838a4abc9324afd95e2091452c46c5aaae1cfa2aac0a10ca25632195c5552c620caa2aac6c50d32) (ReplayFast.packedGroup 6 0x2f5e231849697a7171488749959242254446189952bd12ef626c8bbc978f14bc36786ee977b152c27949b1806644a24d5c63b0e1923464689520934f37ec18f8e26933b1abc27c49958066262634986a109f12616328828e92e302e4a6494f692cb1c0c3a6492180be018402e8920921f1ad49c54725921e23f41be89ac8ceb01b405f97532549005eac3872500d200cc5de8401017226244b88017023a3fd426c81a702f2234427c83970d36417200bcfff002e259c16a9587130a02e420089950b062674ab2896513562f4c31e844d134e12aca648657096a53dc33a89b103e65b824c4c72500d22ef444d8bc7124e1624496496992ee16244c44967817219b420082cf059218cc107955891ff255c2c4895891372ef405c84010e4a01a408e8ff5034e057c374811d006606f40bc88d111fe136427c8397113523fe4b3858512d123de4ad858512b123d647f88f70b0a23d25e9c60325bd2f2691a83c522612f1e5e38017089a5b325e3c401041e02e4a7b82c9048e0bca5dec725118601a2347c6e906560c043474bb5805e00ccaec48d3806614f427948cf87ca233a468c32b0602586a467c2470c9e4fd2392d587007a010c392817110c2100446948cd808200fc35786a106ed2186020803d0c66189c16947258086010401e866d2992456416982d507d2100446788d1268e2332391c16b062254d238cc2b505e119560ed92ad284517560c081830512028a2e1c12d261112b618680fe873b1b8c7fc41038db64b4203ac6590c821b2c85a88bb0ba64d0c893937a80e713f495b404b901a20bc29d4045818e12b402297051799011625680cf017a0d54213804517ae5c9403b907f18b630ac02585d124c6308c1aa84270c5618749fe825b0922028a025c0cf008a0d542e884ad24c6308c5eb803d005e01dc83a80e9084e5c9402487b10f0e5cbc62d4045895a5c140608bdb094212b4022817b208a5c142e8926300922fb46128c8918ca31cc286831f0ca901165de803d005e01dc83a80e9095a41fcb8285d124c60114024804d009602f41aa869f0c4a170c2508c8918e62fb46168bfb184a2ed420a8bc1038a1cfc63487190e461c9443081030f021e1c40687990e9e1ec421d807500e64024a0a850b0b1221e42ea8155073a1d9a430c5d124c6309418f93cd10c231925e0c19d057202ea5dec077007a00bc83a86ab0d5a042407f4bb98b2e06c2256c0cd095a30f25dbc5970aa61434937810c895b03345de8bd3095a00f4017807720ea03a461f859703621e843c693d909fa1434ba28c36895b2f948228bf1095a4764a1f44ad987e165c61e435598da2edc2568355177a5d5c5ff4355976e04cc0d687a318da2edc3c1943f06aa5d6c23a8c0d040e2ee4bab8bc1208a2fa42d18bea97830d545db8bf50b462fe25dcc355176e2f1c2cb8bc886ab2edc63683552eae12b45de8133188230e4a348bb718da12b45de81332eb611d43c18c0d020e2f0418a831d27ae2ee261ccbb718da0d54bab84ad177a04ccbad8475187131065db8c6d06aa5d5c2568bbd02665d6c23a916d18732f346069468983314a42a54c0da1fe1e0cb76808e86ab12b4636975b0c56187424a8bff21960d5463c8c41181a089c62743558c3a432c5ff8c6d2eb618ac24a8c3906aa3036637803b08a230321aac4ad2ece31b4312862d0b9a174410d93eb183208541aa8212981b2edc0998c0d26022fec8228bec98df5d9c5db8c8318e65bec60e4c39a19631e25ffc4ad176e033c0668c3897c303340db44ad895a5c145db8be1018e2f325f0cbb7026631b4bb3861d2eb618ac25684952e0a03940198be10eda1e140838207062a4fc49e68bed007e43ba5f0cbff18da5d6c256970508ea2edc0198bcd17c2530c5fd8bdb007a502c60ecc892a122fb25ffd70519052f86063943f17b3494ca4444ad895a30740bd8bb717c22ffc2d18bd917f250fc3c091092a092ffe5db8c6d2eae4e9c2564be1976e04cc2568c1d02f6037463697572ece00cc35586ad007a01dc83f907501d203fc0a196fb00d22ffc637821b04722f843b1845118f12f869e284ad983a05ec63697572eb611d45db84ad019e31d45fa943f0f16211c2be855318ed12b660e817b18da5d5cbb380330c4a18ac35586ad095a00f403b976b20e912b660e817b176e43e49ed8be118da5d9cbab86250c565bec25653db81da542a87cd487176d307606e8c6d2eae5d9c01986250c563074b5f90f921dd30765db8c1d27b6168c2ce8c80a837114485d53db976e31b460e9757274d4f166369757176e033c9d3cc750b2e31da60ecbb7026617449318c1d020e47663c187a3036146f6add8106a2bf3f9ca0150f581ae5cda614c7a1035d30360768762981708ec9464c098a1214ea602c459098243d429d4c03836e52641704bbd819a031c5de4bff807600e46144bdd8d6e46f25ebc0cf17ad2f16312862b09512ede6368bdd176e2f14baa80d5028e16cc5ff81c2980301dc03f818697ff00f4019862d0ba2173c0c694c52ed2453c0164be3843208f25e2cbb717ba2f146364bd186860a8a5e2cbc50b6a5d425e2cbd1178a00ccbaf8043276e5d44b91975722bd2f463558697028e5c3a5e2c5cf274d21160788844976f31b4609970522da2edc6368bc517a2304c9ce8c051806089c60580d1026a173c218803d0066))))) (q (q (q (ReplayFast.packedGroup 6 0x171c17b81f7111621b48b7402f91b605a44708941120a23dc16a866905ae18ec47686b9005e00c446b828b07861c2445588512a1e4e7c48049059186250447694fb00ba05a44a588e11226240447fc63b11fb0fac91848fb87b20a2a47bc94111b623dc4768169128e238431d83e90d7a196c918891307f224041be86d126dd23de4768169278225044708901128e4db449c48f5863a37e2478c4cf0acd236e02e894a85db3b9c66982651cf9017646d816900ba00bc018806111a20bc414580610c0605a4470893911da235c176894091b70f8c46d48dd8c361cda154c2450551236e1e183e502d2238449c88ed11ae591c4a048cf8d7e489a1f0c31d063e3c92176c16900ba00c4030825b05ae07641768e7a8067251c36588db1176218c0b4805d00c20bc401988cf0cc200c44a089390c7219cc16b88d707c2562483b88ed12260f0c39248db919e1984843960d1202230c1f483ef12263b14493913b2a9a24b2469c47b1de522661958fec8e4b0be494c40338066252a1f0c16900ba01841f082f12b11190e1e38392806700cc490439387de236a019c3930e061c8402e8061006611d426587430c06226227bc57b09723e7a019c393006625045de89610d660cac478895d00ea2f6c47b40338726250432c87030e4200bc0198061093212d427b92ed0e862ef430186b3065623d431d80310ce23a54440831f0eaa4aba27bc3930e061c8403087430c063eda1c9c02f0066576401984f30a56190c1c989b109ee23f44a0896124ce25721c9cfff06561acc3218941005e00c401984f311a614ac39292af078623f41c9896111f6574c7eb93a911b90e4e933839291fb00bc01995d911fd1c964a088ab114a21447e287250d965a2c4b4964c8e4b250432c897d22762642321c6430e4923e609e903c8c87250432c856500c2180c381803309e6234c295897d0c8625da479c6d50b0e4e4a46dc2452a8d1fb61e487ec919f05a447048cb865644ca459c2f717a5227e85a905b2cd5226e32c86728d0b00dc98045ff8d7645c21a4c6590c764e4a0b4c92102d2234c3928685132a17fc1a489270b12456c4a544f78066136429e84f68e4b3ffc49646438cb2190c35b86cb005e499cb4596570b12227444b88630eaa19c4aab8479130214f46794685806605a4279852b0d8213e435784cd2ce62f942ff892d1272250435b85c5132a1b2c37a805f00ba0184933968b002e162444a917f11e64d7c48345ff934205a4469897d0692265401780330b8a190c2ff89ad0d822f9427c8b6f1322133432c845d1f82162489d88b720f615a4467814b11ba061c12183dd123517fe1a4816911a625f44ca86bb1ffe221c4c8456588ba15e48d3434982d200bc01983492bb225821a4c16906920e4e5da895c869305a401780332bb21adc2e289950d9617fc295853d06922254b45434992ae265437a8fc5104a3ffc4ac88ff099e144439590cd0eca04241f4895f05ea0d24924890482d3018430183930aca24e45c089950d96017c02e806102d2005c96f868512bd05a61c9856512b62e0449c899500be0174019890502da245c39288f112f2258c44d857709e625642a5962302d2575244dc6410d6e1c1c45588512a252266017803319fe3e1c23c8fa48e4b0c0c8bf45658aca2f6c4964685a19a1adc01988b910a2226a2b2c05f12722e042b285ff0a9614ac35b89950d960184375889d112a21c47e28685132e180c91b4685932a420c413889907d210e40f98971119517fe01984f28acb23e44ca858512722e0436588db0aca0fa45fa456591b623e42ba845d12722e0435b89950d9600cc03089a917f21a142ff8beb0aca1bac376852b06f2227c27b832b0d823b84392489f932a1b2c35784d92a5e24622b2c9950b0a2e0436589390e42017c019889d112e225444f912720f622cc3ab92350aca13340a588fd09ee14ac2a585ab213206aca9c8c4897d745d48c4904e8d0b236c4ca89391702161447c85750d6e1b2c5f886851166210c44a88bd219a24f48278bea97e326545c086cb127213342678beb17e2433449e4bf1917622e4893885117e12fe646d899512722e042c288f90d962fd639588bb117222dc893885120f61a142668bf18d6e00cc91a86eb0a5613dc47ec32b0d8223f25f5c995246e4b7c48cc91902da241a4d4c8db11f2265449c8b810d6e1b2c01989a90d361abc18184f70a561bac44e9127246a23b24d4d18307ba252a46dc99512722e042c28be911f226a446d4be98c86196425c93292c9926a646789a891f326542c2893917021adc365806121f6419445190cd0c0623e25c0c9950e420e4c5ab897912c201740308b6f0c06132c3a184b91f49268e34390b4933f1614b2649798d822ef21c9c9950e422fa43a3839291f325e491b8b6691371bac29584f2872701843018be900be00cc1c98b57135a13cc7da854b0aee3f7c4c84393806201843018e9517d2265436583931352267c3208b8117d623e21c9c0311d2a2fa44ca805f00ba00cc0308bf113461adc2798bbd0a56152c195926711361c941c94bf1932a1b2c31d8b8111da2fae1958bbc8727265402f805d00c23d1c9a1801707252e0635a831f063a2e025f4c05f005e00cc36093ad09e613e424c84d90b5e152a5dec05f00662ef48954be589b600ccb6d4bdb80be00cc2798fdf0a95) (ReplayFast.packedGroup 6 0x17828ddc45d0cb246ec89d51c994ae296c2fd91c514c2196452789331ffe4eb45288a53149a44ec22e91bbaa2e22ea8d7d081089643a40e694f2a34f1b443678a3d21d229428cdcacf147a0fb4522519981e2054a8c4cb1905ae29328c1c72f0b0a46ea396c5850e5e1cac3968843248945fe10f92f8a2db41d4acd51618686043a899c0bf2b824f7a84cc66529be111c05c840105a6094c12790c9005a045cad9472f8b0a22f4925872f16d21cb4330872b0daa216c52e8ac721322cf24bbc3e315111cbe32e872e918b4d349db895e85b353ec89989d32b0e0cec33192cf2bfe4e7c1f491610e0645b44e788c5136e270c4eb89d50d6a1b3c31d923105b24abcaab8977250e271a16cc65b115a22ac431932f10a219c416c82db0dda1bac22c9171827a50728b7d5c70eed45b696791c50cc657fcb0e916d22de272a823c45d2aae15e4823516fadd2112c5ff84e5041a0d9c2908f870b5e47228b0c6632bfe45848e2516da1d22cd28b0d525139d44ce89991610cc657fc2c190e91395458689994fb13a544ce2c28b6d0b0a160c899515d85ae2f228a8c10f1fcf3f9ca38514580fa028a899cb4121d35ba48d7923697ff48dcb74822f041a112c37386652b9a43a428f837f0236050c7c3802f096517b62f6900490b3169c42c867083f32ffc3be81f8986b0b5c61a51318dee4842895c65d227511ce2738472a25300ac0e4956f0861447657283c714f5443e1a29258a1fb4ff418f87b10f0e30aa878c21f068a0c6c98a402f805e43c287cc02f24d5058e017816288e700bc23950ef805e538a7f2c02f1fc943a6017927a86e300bc1b844c9805e132286ec02f2d8d228601788a0a19300bcad750c1805e47a285cc02f2ab5422e017951ca0f300bc83c5085805e547a274c02f09d1407e017901e9dc700bc771507f805e4b0a83ac02f21dd41760179458a0b700bc9e45053805e473a7f9c02f1fe541160179160a02f00bc864500f805e4542804c02f22b93fd601790fc9fdb00bc8744fd5805e42e27e3c02f21813e1e017908488cb00bc2324ef5805e422a779c02f20e922a601788a885df00bc1774ee1805e405a662c02f201d00b6017802c80d300bc03448d3998a234c78384791de9234e23e88d2998b3334664847719893b1610f82271d41389e66e82611d0937ee3558a6f06a931de35d905298eb543c4d4c9a91129226637e9620877f4beca1543598d561a8435386992cbd059601783d3077e47441818701065605948f8889909ea1ac411983592949084e3358663042531be01790dc98db04bc0854c65891610da62dc6452d112ed63228bb492fb00ec4be48c388b2230a4abc14512ad30360638c0c8b8703c42e1405d85f20172624c0c72e8d31061e39334987f1abcaa54b958d762e52476c57511d930f638091e09793090c5e44c3981aa5c2261bc5d12ae1119e3308466973b08745ce4c2d8d6a4e0a615c12b2631309607694049847113ca5048b188de22c25e0c0d717812ffe060940e89c7138cb344bfb89c657125fcc30d2bc52fd6195933297e30cac9ae433186560cc219bc32b066d0cce19583328d8f0cac3634be5831a4e925edc32b27a92ef61959198976b1ae49b44b958de648325c0c6f72435270635c95a293630cac7ea48658d7e21924d6c6b72cad223e35e888e93531ae49af49a58d6e4d024d0c6cb29d9265e31594ee932b0104a044991805e08e487e4033aa061674ae0400188f200143b6808f0002002c019498186560ce24bec0cf283525e609580eb0a1a24b49f448c38b32230a4bbc9d913860f244d9460b8eaa3f6417c932d0c160e7a201c4030cd648b20b2c02f2a320f4c19581651fda0794845496986ee0dbc07c953092c759348a294fc92c3167c72c495f898645dc2558b9525cd25762f589d692b70d8c3584655838a19524acc28504e6129a2f3c02f008642142f3433586560cd24abd3e50385254609d85a1035d24f6180893c9297115c002494784c65cf24a0c02f28fd24f63749238927303049ed492d8ef62044053800b0875249e0759424924304d418e838692371054227842c923308cc3014917817e1d4a489c0c7019e33ba486c70106064e5a483c0b90cda0fec8cd420b805e19b4372844b0bf24464a75820b210a458408c8528920b031ca44490188aa3de247bc13d01a240f2476c4b922ea160c41d88532cb923a64ff89c107da27120ffc19903fd2386195937291b705e409f80f50316047ca3993a500fe0fd47ef817491a304c408648b184a602dc04445678fea436c42188b10ace182438645e7a59611342f384ae918704dc28396b2916b00bc01f911c8eb7031405546898a364ee4014844c82d30d0ca01406184861d6c5bf405f805e0cac19993330d5e4322019c47908aa4692017c8c3005e05a447089130066490c17a8301116a0fac4804033806625444a3805f00c20e5446886890d9a22d449e83e90cc63eea468c379005e23441e1894711b624e435d9285128122d601788d10786230c489816911c2091446d8939116a0e7a46bcb7f119743647e348c3919600ba362cd591eee0a94761405d8d7a0f1cb3740318d7a59aa017c03312a2230c02e894b29f600bc4a0866911da18ec018816911d2243447e891a806323b435e86f302d242241ff95f70d8a1b2436f897d13222694474890d099e)) (q (ReplayFast.packedGroup 6 0xc541f493011b463a8c14e931326524cce371830106dd4ca609f8c4f147a0b240c892f91e8d4c663b6878502094c4e7a393098e8a1d2c1f190df037a2fd49c75301826a4c4c08352f98656047c092830709be437c44c874aa5df1a146bb407380e6152a968c51b2587050c2a54c6b8dfa1bec3a34a3f98d628fc6454a4980e2054a51fc6ff0e02161451f8aaf07e2292251fc3ed07de28fa958d10928e14ab69778fad0b3e3eca689c039006a344a74ece9d255a087c75152ad9da63a7611082271d394a96752821f1da94a1670782211c61483e1ab96589c1b064c9c74cad9c1a08847164ca999520884656479586ea028a1e6d2e312350ad615a822b04210e1eade839b0f121fe41e6416982560d0c0b48795070d45fe907802c987f0c4461f4f85853e45fa4adc51712b5208e229882292f311444bc4f7f8972286a713d6d30119339e09a8762997b32f47138cf908ee339a713c47908f63e1265ecf7f19de11f47cf42ed85da32f4713527b8cd259ea43bc24510ed49be217802ca4d707dc61648cb91960e92341c3c904861924341839ea4c716ec2db8941828a038c4a047ed84861fb21fac65907e94926324958c87eb090c1e4937887a70f4c1fa5245807a00ba411c0bf12f12086118827705e5201623b8455019613044118821100a43fc80e944c908b116442252438d361abc278522f9396276c2c489cca45b09bc13f84a6a20f008408b80baa08754143bf843c810b01fc04282ce801b04d418e800c842b050c116835b198a085482194d90be5439609d9106883f439435884d9083d0ade0e382b7008240a413d846528913126067847b18921e843d1878d21fe4ac49ec522781d64f6290dd31f271d4846379962ca41b1ac44fdd1d90c691b662e282f90df21b644e2d567246926f60e78214936b26f44e289b52c7e27ea825cd1b1c160a7c70d40af815e132a4ffd04b0c4251f2382c2f90e0927be06b806893db27b44f789fea3d3109c2188355226d478601f804106d947660e8825900420c4a8e8d081039a58628e7c041045e01a20e5c1cb03dd2c36121966c93f3131c03449f18c42186c01e8043096527be4f789f2919f09149f347dd919e1f747e949ed93da27e42c189f093db161c2c289ec95b735449ef8cee94eb065c0bf4a4b8c46186cb8e4a4194822c3456d83eb14e929065208a4b07e22ac2520c3ef07da29028e4c02900560c4a2a3c0670a8d1c1617b8a0a8d030b0c24e86348c13182434087050ac146c60de85b889c31af41e384e0a35f0c140f551a7a02e0cda89ac6b109e2109c1aa45018d9e21bc428922f0bc21404375416b862205ac1dd50998d6e213c42885d90dda07541bc833099030df436886ee90ef196c43b4beb846a08ec19a4be98c7a12e46084bdd834a06a40dc812293d3556420086331f0e0824a7b490f85f22f4a47cc20f2131225e87795e700d121765918579161d1f5637486e71fdd107e20f84328fa7030c11182a105c21f543e94859846e08cc145482581da5be240ec0eb28091d9e2458434826304c42298c088e4f032ca4446738d961614393460b878e182a20cc381083229843a09445239e294a20cc3810b221adc36586590ece294c52786c1083229349a68427135a5684a7e956901a2217c8938fc5113a44ec376813d1809106632c86cb0702164431c88e32376294426c853d126613c452c842717ba26b4ad09569027a089cb494381904a19cc20c8a550702160c527874b136e294426c8669103a53ecafb94850dc2293451e8a4507d2193423186d105f621644d695a510b92166295859b0b264dfc29185fb032639a240ec41914aa19cc42c8a510ece294c4db94fb147a1b44a4283ff148a0bec52784d90d820fa431c86b708ba12e42ba881d084e5a3442ec6f70c721adcb4589e9113a225c2ad88631fb244d41d348598b06209652987679ffe293a339c41914aa1d34339912d1ff2294435085831fba294a339ca610b0a161cabe441994aa1adc20c8a5f0e9a1b0c53086cb24ce01d485a852f147622ec45c8a4f14a20cac893885109b25a3a20cca550c721adc2e288e3149e1b047ff8a530dee0e043a588250a5614e4297853714a213649bf95ed14b217ec21c86cd0cae32242f0889910da21bc43882f510ba220c3b38c310bb219c4339841901a212e411191a4904b295447c874d0c721adc42c8a510d9e2fac82789ad149a227444a84270c9a118c43188250922143c25a84390ce246c432b8a5890b3295447c874d149e52141f488590aea2934a7c96a32b56474242cca550c72243c52684b910b2169c32b885714b221448d3968a921f19a437e864d08c632047d88635235e17ea47cc6390702297c487912d14a10e061c08a4d275a293a1c0ca570c721bdc2e2845d070215e45278a5f2cee5a8c84b83dd1476280c52292350486217c43b8e970cb229648e28a608703295c31c86b711c62fa452f95572d6a0e0445688ab0852218c42891c9239e298436591bb2d52226c376968b0976088c47c51c98972243cb5491d914a12fa652b86b7239229545f58a5117d216148ec4be98d6e29545f58a5117d247668968a60a39347247da51cf8cd20e748e2912d0e7a28f452c91cf14a147461ee8a03147658fc52251cf94b6195c26786cf0dee295c35b85c50d8626dc1ff8a4505f627a4445850310da) (q (ReplayFast.packedGroup 6 0x1a8c07193cb0386132c0c3815b00be58542a5438987c61d321b4c307065613e46fd84892842405a19fc2c526a10c9e1958189279613e2170c2e106d20c9c71880cd02660c5408387830f4606dc2c883e30e9a3d1a193c32706d20f8c1708315067e0e243a68e708713033409780eb29290cfe193812f0212089c1b483df07c60b848f8832b062a16444518ce12602081c19d8343067e1e043c48e4522121fac1c483a11b9e06045fa8297058a2f2a1d0c33b0786052c0bd8cb5153a4d448b283a11c052a767228297058a2a72670c315064e16440978c4fad322f825fad3510816102419a86af060e0c140d084f9043201dc944842f21090e8631d86b504c20e8450c432786d20f8c1708315064e04d408387830f461d34b9f8e708703037c26543278b22437c1c086af060e0c9c90083010a8604d40918d771b0a5ce45f0438187022fd419a4381a1be16441138315026a4c04083833b0f021e0c88487a317c235dc70783411c8a313c6e78359033a0e046704359a1be0d62670c19d2606347a1acc359240e4802627c19921292fd61ef90289797347c061940e953b4f7c68f436985c20c541b48e310fb303341e7c13328d6041a1b4d1f905c20c541e78369114616443ec48a3825e089c9808207068a1e0c70787a317c11f6609782270d5e0cac18a818909f20d1c9e59301040e0d143c38e0f1d6225f4759436985c2060c1708189062a089c1708135020e1e243f583890f061e8c3c3930123f20c0435786a317ea47c41958079240213e41a387d9007e505c0a1805f0332057c09190df09fe59dc39d836889ff1d343a584ff1f851f666bb8db1019a25f40db8db30b224f2a1a3c043068d0f3e17091f906021a8c1978041208240141a385f28703030c68f434783120d1c0c143698da217ac8fd8af715d62bb44518ae4868f1abc195807909f2106c83f42e1862a0da402082e1068e05f40bc8cd91bce3cfc06480ed020a1e1c3b793f32912098423a847b20063cdc0718069037e132a1a3c04123f20cbc79286a30d5e0c048208229200a0e0439c85f31b46336413180c91c4e01ac223907e85c30c54170833b044e4c02170c3cf23e20da417083e302fa05e418a87d9040e1e243f587870ede0fa41ef83c3025e089c9808389068e0cfc6708a19153a1be431d86b507421c24b9e88ab179622346274ce1862a0f3c8f8836905c20f8c0be81790fb201041958ce112ca313c1308e950452401419390ef20161032670c0410d5e0cd40e3935111623bd2627c17d07c633fc4b2cd450e991f6610387890fd61e1c3b787810f3204bc113930107120d0c4b28ded19c2313c7b780c904c25224743847b200a3d9c68685b521cd0b861e7836923f20cbc9a88297040e1e1c3ec90410d4640142f9822704521abc9008147198a02f4170825b2051343698083892c5225921e7c227062a0f3c19d9300989f3384b9e8dec879f0da48f883cf189e3432628cca32e7a3592627c17902fa0f8c09a8315020e1e1c3b78c4f18a24ca46e24d0d826a0c5408387870fb2089c02091f9065e0e04357822926a2369c14b82c51a1a00d406190bb2546328c39cd4a924010f3e1138369026a0c5408387890ff21fac3c3876f0f021e649808389079e0f8c0be817912ca313c8739005066a1a8c18287390cd60862627c74d21be06f40df85b5024a36cc6518d65291636f24b2c5eb0e8a33fc6fb806f01da05421e7c31523f20cbc1c086af200a369c1e790e71a8a1d34b519028879f17ac1e787030e8a37121c0c13f00822fd4197811f045206ec034436986d20e0418a833b24b10e061b483811d46081c3c09109062a0b5474e8c4f1e5625947a391f108120a5c10387870fb23d0c69381791bce3cfc46a8cbe9a4f47e479286af1a8a349c0e181472401349e05e80db05c2098c66c4965831e06546f396251a790e061b482070f121fac075812f05aa3a748f88315262a0e2419d8343068a3abc6938ec306d2081c3c487f9062a37548fc8ea707021abc16b8d4507a325941e84dd59d7e0f8c0bc874d1baa235475d8d8b837a32fe2a989cc87033afc39a8369040e1e243fc91f105aa0c548fc8ea70d5e0e042048d450e9a1c0cad596a31f860f443118263059a4a2465f4d458b6648021c0c315037a101c0c7975d14aa23941c090790b062d12693c33b081a17ac8fd81bd15da5d742c38ebe989f0d2c92c4369a6260cec8f882d5062a313c6d18ea306d20a741f48c691a7a0b240618a452d22062c6f380ed281e4b340824c69827e03540c881c321be0492627d31306760b5474e91f1062a04d408387810f121e0c88487f9189e349c6348d8b1b5e35142048dc51b1600e416a83150e6a41443a687032b565a8c1f18fc31b4e188c1e882cd04c64a2465150518b6616d46db90511b6535160c781951aca58946864c69a66a04fc37e8eaf18d24c240c8818b1a8a58946f64d278dfa0cecb8c83411b1604fc6939309824a047c37083072471349e0c8818b1a4e5d0c6ea4c4f867647c49848341189e3146628840ca6133b0c9848d8aa6270b5474e91f1062a4c4c9808368a66b064c09f9329023e0f8c5fa5329827e064c09290df2c5d31460de81930e963712627cdaf26123dda1b4c32b189e31447958da3027e064c1b4840d024a047c370931e86d3064c195893d06d2486a989c2d51d3a) (ReplayFast.packedGroup 6 0x3e5ca4f8fa087a30c9c17081ff001237bc63d8db302fa3d4c06d831501da04143c487f90f0244240a28cf707a2480497584f31f2e136467d8685043e3b847594cfb88a63b84a218f8899ef036c0a2825f1d1608cc770942f1d6600f4b128d4e98f705f47a980db062a03b408287890ff2098c2d9874d207e1c0cba58f6684c705f40a2920125d6137c26c8e0d024206f427f400985c207fc0a2832702f205dc00482628fb351cc0c580f50fb1098e1958dfb062a33fc0648fa51f6a3d84647847b04c6024c3b68785185604146e280e928e6062c3ecc93d023d00260ff82e1028a13ec0bb8179064e00243ec85b30e9a56acb518c7b01a2325c34282dd1efe288a64bc4b7097a2c5263dcda71b7a328c23d826314351f66170832703fe00240a284fb02ee05e418a92011c1e137426f87870ede1f6401b80eb18f6325c67b8cf30b3e33ea64bc0d11c4e024c035847b096e325c342821f1d7533ee0758cf308b244542838cfa98f7034416e943919e6098c7ac47d981a2369c65182631c7913eea3987d909b21bec4b2400982ee05e40a2831518f633b47a987d90192098c6d982071c4e1e1c004806d0f6213ec6a78e8b007a0354119806887a316cc1e847d9865637eca39818b127a4be20ffc32703fe39c418a87d92005208e2cb8fa28fb33e942d18fb483ff07fc0c088230fb207fc6bb920f040e1e044248dcf0b22060c7348e6d07c6154c3a287210b19208e06681ff062a060c1f18fa90e991f660ff882305c20524193832b062a37ec0c183e307be0c8c3a687450b22437c37e83590ee24b3c0d280d3251222d48de8475071603a434487d9147e396c72981052bc2513a3ecc315189d1dc637e93250e664c7a1acd0df06560d64939835b06be25a41a941ff90460c9c17082d503fe1f64722831503120ca43b847d983120f8c3a690df0fb139160ff831503120f8c96a874c9c7b328cb988dbc982b3e747d095091b651f660a480f528be039c87341ff90460b84193901903fd0d1e3e994a483ff0cac6fd817b03fe35dc0bd8e6d062a5d7492c850d0676394ca5283470fa708cc19b41ff982a38f40a4831503fe39143ec91a709b2147449e8325282e380c0cb825f0fa6347a8d3c0f517960d7c8d347d981ea30540a4832b21be2f2ca2f87d906be0d4c26e9313a59612aa951c32b1bf605ec39980fd064a136c9b584052c4d40661958dfb00f2208c170831525aa1d3463595ab2d46028c97d893d2af53ea62c88d268ee328fc3b84823864e0c547d4882303120f8c80c874c90470c5441192a31bee39c406696e6a547208c80c920f8712060a411c17b00f2480426e84df192e0c9c18a88231f533ea47384823864e28fc90084d925d613cca2184df20320b8418a91a710463ea6627920f0b4616947d4520f9f3a16847cb51a7a41e13fa80cc3270b711f660a087d8992f010480c4a3f819a034472d47d986b6048a193c2e1064e0f8c1ef83230fb20cac6fd8c97147e16c40a2916d8e9a414251fc0e30b62401c3a6803f203e064c0c8838b22da516ca298dd52e22147451f9238992f0c9c3ec817902fa038c170814506520f8c90092eb09e6137426f84d921ce3b84a2192a3192d33a69fb8c392c55325e07181451dc20c5470787810f1a469c67480c30192325a8d3cc3927ee1d248d34db9820e30ac09b8db899d3383c6748e7388ea10c2707c107185604dc6db4ce98f021e1c884876f1c1e39cc1118ce89ce709840494e0f9a4a3744b128e728fb3383c19383e30e9a1f64738530986564f2c99f52b5996a03243b847d9862a1f628d3cdc511123ebc2848f909c1f0b84193832907be0c5486f84c709864a8c0a48ee1234e4ad496a8e0f019232d2981c0c30192324296ac591189d4ad626385af098616441ef831502f6028c944806b0342313c95a82df13654ad66bc92d51a41469e8d390e70302008405152a3898647ee9b19200a37b050487347719c0635dc65a822304c21dc4342501b854219d2707d01b25de380c65a8e0f038a4ad2210c42109f133a66798ce91946114c34251a782823caa873c8b50716048a83cca2505ae295a814c06d1c4d406683f802d038e0cda731d715014d208e80c8e631ca6114c977432785c20b54193814501c63a9c0c3882320523b842659007031e056c0ac945309b241e402d8233234d41e666287d1072941460398dc4a0533a9c071814524024bac27986af09b2132c19b8ee1091208cca218069007a00740f594c90521208e17083271d4e061c6f680e3028a437c2d8947325d6480427986af066e3b84119944300d200f47c88fb71b8a3ebc67f88231ab13a9e071832b1d4e16c426593cb014213e43578337252608cc00e94a89e4b004c9594ded81c616d46f684ca864f0b840c480df1d5e0524792832709961abc0508337252608cc00e80689e4b0b847928591062a400e6278e709e5722d41c58bca9e4b3abc0a485af267a0c9a757c1891d4f480427984dd18e13a8e09996992dc53a1e0cc876a9bdb56ac3a64de780e24b526eaca2305ae2952627c133189d351628392b69a4f04cc8de48a391460622686c3890311338690086af0e9a0f8c8fc4bf581b2132a5e5c0f502452a76334914491470cac8fc832f03061abc03c920109f24acc2a181e729611faead583a1ad46537202fd1f90d5e48040a3832b09f2)))) (q (q (ReplayFast.packedGroup 6 0x341a33dcdc71bb6357c93a94868cf3480435784f3031219e433d87eb803a4a4a33dc4dd00d2027c218467983123abc27980630fd616e43a646059bae37746e98ddb1abe329401c822101d659920ffc1bf038201a204ac09507be4b640ff45678cf6181433c4169958e2dd458d8af51696297443585790acd025696c8947012a0bac301816900ce48042a581ff07c61d34a498335060247c4004912d12c933567128f1b0bce31ee2d18f0c92cb1d342058ef10bd3466cb8541698bd2524c19a8301060e180c03390df0246086c351809505d647c400483151ff2102c76a8d9902d23bc22f4c09503fe0f8c3a289650bd217ea5ebc63b0d6a5c6a2f4c32b09f2524c19a8305060247c4a7992cf213e17a420449b1807a179e69c8e250182349a04ac94725b20cac27c9493065e179c04a817d02f222c23fccf031b32515c78f4095865613e4a498335065e179c3018067045e08e433680948c5f34e471289391bc9025635186a907c60cac6fd8beb012a194a27bc61f09ee15dc589461f962a15e45a1408581be3c92004c00925b202121fac5771f650ca65eb84ca810b021435787f90011085630f862f092907ae8a086bb24f9021610a808513620f7c1e1800923e207acb3b9493066a0c0463d832923ba44b48b2863b2e220fd432c86b50d96466c8db4329842a07acb3b83df18f64594042800929260cd418086a302f20f0c8f890df037a2354a8a97110cb20ca41fa4c7b8656085404284f9001205e40be88b10bcd0ca631d922f0ba5021610a81eb2cee0f7c04283c3001247c418a9493066a0c0419486a303d63fe2638d189143517a66388c7b02b60602206c2d714b90ca68b297110816466c1fa8f2d0d6a089ca749300812b0c1c6798cd503020064129807f06d20b3407391ce810b025400481eb05aa0ca418086a323e20cac27c85e7010a103480a8736810b02140c0860300ee5982042c07f010a17a41644329865200221fad70b16ea28ac57a83f5158d0256004832b09f202540c0815b0bcd335666a90168bcf524c2f3833499e71e2466ac05b119617f204ac32b09f208546fd83df001207acb3b9493066a1aa42f38c71012a194c33691448bcf17ec33385e698f70c1c628901698e31e24628c05b0c05313e3c4928897e3239416b88d894cb335469d90291b3d232e33395cc8bcf1a8cae6907f083629920f5c00925b207aa193c5b3031107ae0f5800905aa08541f183df13621d342d985af0302313c2f386af064d179e10a83df07c60b5400489b10e9a16bc0f585b30302313c8b2814b21be1d141e191f129260cd417a86a3060e0c142f38bf11432286c5018a2b048a232a5f8c2d72312291452e82431195179e1958dfb17e213e421785e70bf6056c8424c4f928e0f8c3a2866b06561d346fd86fd21be0f7c8f8949309f20cd43518307060a57a42f386532b0213a4835863322b1179e976842f0c0652fc0ba822f00fe179a040c03d0102072477a4c098d5e48025f5c25322ce0b324d8c0092402251e35787f997d6180a0f5c00925b207aa12fc0c31a3507ae004825f03fe0f8c1ef81eb07121d1486f85432926002419a96b1060e0c1435184b50012473c1c3805b0f124a2405180250bce12aa3c4c3070d5e026480b43878c02587403441eb865637ec004920109e61a9c35781ea84bf002412f8329a9260cd20f5cbeb066a07ac2fe91290cce0c9e8b289b120f1097e004821504be05f40bd83e3062a1a8c357830706020c1490083890e8a164486f854311aa048c62782e11b9a396472b822f0422154caf489cc85c33b146278e2b1ae6382c1a2930084bf097c26e8c7109e6098e2d7838884bf0cac90084f90b5e4f2a10ac00903ff524c197400985c200241318df703fe0c5467f80c901da04143c3876f27e6251c1308e9506523d820ffc1ff01b605f4193800904c637dc1708145062a03b408287870f6208547d280d11b8a097c1198cc51f221144342821f070d097e7b08e9504be4ff41c3cee11d8508561c3831504c600246fb80ed020a1e1c3d881ff01b605f4170803f042a08cca5442159ec20cdc4708e95060a097c9fe82151d850e1e18a832704c600246fb80ed020a1e2c41c81ff01b605f4170814524021abc19b8233198a0e1c7d28fb51f5e3e446e2859f026e1164604438785c207fc0be92010d5e0cdc11980db1169008ead596a30146008c0f5426384c60e1c0ff82e100120c540c383e3065225943c487f90b661d323fcc0d11c1e1e1c3b787f918a21a1411182dd1ba25cf465d4c5188b212dc67987271be51fe66288ca304c236123c4c4df09b24e3c2f9c1bd0e99098e0ff832b02fa036c13185b30e9a56acb5180a300464a4c35787eb09f1098e17081ff00120e1c13180db02fa03440a2831524024bac70786af0f020cdc3c68233198a1e243fc821f0be63b8475a45f3a806249c19d8eb1208217cc80247f981d600dc342943908a23e2a3c4ccc51aca36f46db80ed08b2167c88a8db10a0637021e8c0f127c1098e13180db02fa05142d9874b0e9a401c81f95ab2d463f0c27f80a321a614740108122870f002419382e1062a37bc07681050f0e1dbc1c38ced0192251c9f98f5304c20ca47454387862a0c9c0048def01da04143c5883903fe0b840be8f5318f636cc09583d1009a030c16f83871a9e3d9c61c85910b66) (q (ReplayFast.packedGroup 6 0x3b498c94c68e4f025467b830706021c9c9dc84aa8e4f019c8284679a9861c9c697401980d605f400c805f9d4e008e02f91f90b62302200cc06b01b605f40f186792b56008c051833700321abc39c467983c601ac06d817d0cf206fc61587eb240130ae03581bf2daa036c00489658b6633140348789807e1fe233cc06b03c65b540bb809500120c543a68df701da04143c085e7a2120d6678695051a71078e03580db02fa0cac02d87890fa501ae00483150cf20d640f1818903020f8c035807f1c1e098c4b285e70b2216bc61584a10266041c3c0878d19f6327c6678cc70a1a489a615c0091c49179e0c480950bcd259604a835903c606241f1806b030201fc131800912ca391456dcadb018e033c6644adb9956032c70d4965812a0d640f1818907c601ac0c0807f04c6179e004836987123c82131c05b065637ec1758cf70d521abc183901720fe13e420e8653057901ae0f1818106b219e4004831500d6098c1b485e70b2216bc6ee45e786b2078c0c0818900d6098c2f3836981ea019c1758cf706020da486f812284c7078c0c0867900d606241f1835900ce0194131896521be16f45e594331e561d1418086e31d6a54fa4b2c1890bcf002418a83891d29098e0f1818100d603d41ac80670cf233dc180812321be3a8a035c1e306b219e4004831500d6098c2f389650b2237724b2c065099611d4318cd3928f2334a2f3c35903c601ac0c0805b012a0cac175822b19ee1a8c3578307060a13e41b490df28863e1c0b843698d52019402d84cb0cda0da2131c263031113ae4b28d15017e32aa1b4c6af06d101ae0f18679012a00240358631062a389c1c5c38b0bce13aa318c31519aa0c54615891315b50f3e69d8e5880d70254004831500d634ec1e78e2280d7078c0c483e30e8a0f540c0835900b6025418a82eb19ee0a5c70686a3060e37cc0ba806b1a160e2c6a685e71a96346a2f3c0cb018a3242275ccb1017e346a1c5c0c7019e030464a41e386b2019c032805b0656179c03b8c4f0c620e2c95984f909be136477a90e703c60cd21c5c63106b2179c6278cf7251219e404a80091e4213ac0bd847507c6019c032832b1bf60e242c890df0e8a1bf43b892cf1d760e2c8de868909be4c7c27c8731207212a275dc32b00ce1dc467b8315066a08a4999812301d204143c58783108e1e8c0d88d0d9c3e371c710857d8aa615f2318c3590bce313c67b928900ee13ac0bd83e300ca016c33c832b1bf6002464981e3066a08b40e986230c6218a4319824f1f7e34342508eaf0ff1343667b83e3065637ec004849125ae34342de8eb380ce01cc6cc4d0d8e8a1ccc0d14c939dea13e407f926e8bcf324c00483151a1a3acc2c885e69d6b08a419a4eb380120d646498d0d1d66019c98486789d670c5466a4d0d86b213ac1f186791a1a3abe2d7874c9a1b324c04a8009062a34ec68685911cb3349c7114d0d86b20e242754c9386b2019402d832b19ee1e26357878929ba13e2275c06500b61f4c3c4900886b302540048359192613ac686953d1e41383e03f803d07aa03d4a2f81970a3a383a275cc9306b219e40048e5909d63abc18a8cd505e602f456d8c2b9cba32dc6bc8e6b1a4230ac92994c695b70bac14b8fb9062a04cc08387812212349c0398adb0b4636fa757c4eb192619e4751d2d1095513ae72c835909d60c540048e959c4a3c6c78f85971bb9396664983591a19342e6a681331a4e041c3c091090152342c2ce85a31aa5324e1ac818907c6060433c80950012437c6498543007a01a406b80bd1c8b164471183151a4d383e0ba8df389b611cc2b54c939be6383c2c88c931a2a387c655929d1c35324e18a8c929c1f150c18a82eb05e602f470785bc9c4f16446938e709c1f0a5c2c887452b0e2f2c6938d4d9a3e352c64d8c2b0f0244240554c9b99364a746ba4d4b996235cc9ef92cd1855342e6858d4b2a123532706c407034d37ce2c883150b5e13ac6eecc931c49374e2d194868fd71abc1cac7eb00d10d6633c8359072a56646d3c09500123c821cac3890729341e3178f170b3a3c1a317c5a30b2e3c221cac32b1bf633cca52874d18d656ac49e92fb20110d66acc8679001216442a18db91b4e0d641ca817b0c5d0e5600486791b4e0d642a1839506021fac034893981be16f21acc543072a0c0419d8db921be1644acc832b1bf616bc6e983e302f61d1437e8d0706b219ec15189389ba7150c1ca83011b72060c19b8dd30e8a1bf437192a327ed374e2d791551f85374628694289b4f19e42a18db921be1644acc832b1bf6002418a8cf307c605ec31785af1b4e1d126dcc03d01a601a26d3c7210b22341c69d8d4f0cf6349c68a8e1f1c36357e95d8e209a9f1bf409281210ee21b8c81d4d3ba4f249d46974c4f807a313a679c32f235e47e233cd2010d5e025400486790fa60f8c67b8cf30e9a3c82683c1a10ee2069267bc231046e0cd23e9c7d323f119e604a80090cf23c8433c809519ee480427982eb09d60bcc06b8057017a037468392ad24c23e6472e4d079a0e137418a8cff086236e469384750f0e5d8c6904d0789b2137c26e812302424b7c4f44cf78cf233da67dc0c71a4d33de04a80091f723c82649c133020e40dc64946798cf20e24679d20109ba13ccaee8430992706bc4b2c0c70182324a4a3ce231d46334249ccd6b1272) (ReplayFast.packedGroup 6 0x4c90086af066e079401787d309e601ac8fc81450102137400a81c1198a06f40c392eb26620cac17891f707a6265ca67402f807a300477a4015802a005e84d8430802b0f7c0c390e104da063c44b899525ce10c2009c06b003200240a38105037a07042d98013002a07fc6628788802b0f7c0f387d311c20cbc180811f1dc20592009c06b020a16cc0e081bd0b22051c04a801907be313c0178ff5198a005400982f1030e00f400f82632ac2005c7d18fb31aae33f427d80cb12c9098e1ef832b23e247e40ba86af23ce54a2082c06b028e025400c83df065637ec004826304f204140c38cd3060e070c06a892718861f62183c00904c609e40828cd300320f7c0c3806b031a062c4934105801202541318279060e01ac0a3801907be0c540bb80db1bee070c0768105112e1e0401e85e684f30c1c035814700320f7c07090e1198a00bc0c3818d095500be1ef80a104f200ba183c26300d6051c00c83df04b6002418a806503ce1f4c627828b065e0c0473e81771dc23acc6f28e9f18d24994879835884c71f3c00c406b80320f7c00483150312060c050809d010201aca1584cb0b22437c2a188a31e563b840b289f9005e09e44d8416587be096c00481e7189e39f47738d9921fa3a7a040c0a123f501ae00c83df03125a8c035803d02ca02042a18db903ce1f4c62788e1296a1a8c18285bd037f00f40c1874509d21cfc0cd9626810300641ef8189013a02843e78081005e09e46d3408180320f7c04a8009189e3c82035c06b0b7a01ac2a1859100320f7c0c4809d0142060c04a96a300120cac3a286fd010200bc034801f2a521abc8fc94a525462332040c315189e0f3a035c01907be062404e80a100120c543e7806b005e09e466a402f86560cdc19786af029200bc27c406b862a313c66a402fa95a01a200cc1bf00d6006401e832b1bf6002402f802f24024bac35384d9094237b404081bd03fe486c60c87f881030cac017806b003203540df8ded2402136427984a109be1abc3538dfb0012132c244942d01020cd4b8691bd0ff100be0df806b0032035401e8009028e16c401781c309960644ad584a1016a098c3a687f880bf05f402f41bf812a002439381bf1e41078e78f85071b3106fe183872700d6006406a803d06d206fc0f18069065637ec90086a725d613640de921b09ba1abc279809500120c5410d87d302f2334466387870ede0e54116944309fe378ca448cab1b2632ac23d8d96872b0c5466387870ede0cd411494430c0a10c427f94b683c70c1c90086af00d6006406a817d03c60e521b4c30725d601ac00c8ce118720da227fc0cb192a376a183c06b0032035401e8147060e01a21b4c38909fd0c1e3938019007a01ac00481e306d206f42d98cd318d630040c387d320fe0c1c18184e702e931ae00480950e4e01ac18a81791bee03b408287870ede31aa655c685096e3c2a64ac06f0092032c7838d931dfa4a847844c6b9e1a522c78d436983c601ac0a387270032035404a8009038606341b4818698573b2c6c9910f1d311c9e035801901aa0bac1798c4f07c602dc13144fb9f4a11447c84019803201ac39396d509f6407c3f5c0e3001219e461587eb037e16d466280090ff11fae0718009062a132c23a87eb1a72530c9298cc69857002461585b519a530ae07180090996334c3f5d5ab25d633843a48145198a33a233cc0e30b62132c23a95ab192a51e43a68d3889f701ac39396d5003202540048679030e13ec3f58cd092cb11ec88094c68fd7002490084d928e6025418a8cc70f024424a388d3689f7006433c818700d61c9cb6a800909f6437c1939473124e334a27dc06b028e006433c81870e4e5b541958dfb00121fac27d8c450fb11fae004809500d6006439396d519a21fac493cc2b0eda1e141038d988fd701ac0a38727065637ec63587eb0cf21c9c67947eba94a24f42a5467980d61c9cb6a8019012a0cac6fd8009062a05e43f590df037e06f40e0896524024bac3538cc52436331c3c3876f19a2249c6888d2f1a6611ec33c49278f021e3405f8cab1b263c144938efc8fd701ac00c87272daa1faa663c207020e04dc6ca4cab8f0e1dbc3c09109298e49dc6ef47eb82f20f8c0048c95012a002418a83890fd532563a68cd28e4f0064035805b00ca019c3938c95030e1f4c3578307240216c40e184cb02b6405a64ac06b00321c9c60c8095065637ec0048c9521be06f42da85b124024bac35386af09ba486c6638335045232aa663c22d19574b2c3fc4c9580d600643938c1900ca00242658475071218c260cc06500b60bac67b8c4f0d5e0c1c0bc92010b62132c45890168e4f019c00c806b012a0cac6fd80090e4e061c3e986a90d5e1f6490084f918320c9c6278cd11e1a34e4648d29d1e35313e1188237065d306635786a3030e019c032805b0386056c83f841b18311ce695887808e4f00640358095001205e4393920109e61abc26e87388fd737dc07681050f0e1dbc615473999ee334418a8de301da04143c3876f1ce619e2393c06b02f2006404a8009062a1c9c86f81bd0b661fac39c4c2b9a723c34604d4c71e351fae1958dfb062a0bac1158cf7052e1aa435186af243613e4a218cff1bee03b4082878122124f7c6878d4928ae355a393c06b02f2006404a8009062a0e2439387399bee3c3469c8cd31e36))) (q (ReplayFast.packedGroup 6 0xafc1ca92cf0bf614f47f78543085e123c24380990916027c050842706aa1bf41d9954f034e068c0348159005a0af41dac3b5047a072c2c09128876b109c1aa86fd039e073496b87312add0af615e82ea8767027c96d4395891e0264050842706aa1bf439a8733132e55bc358818307660744ac0840704b10afe0df842f0132122c04f80a1084e0d5427784ed0dfa002415f853f0dc22264a4285292c2a43241f48735198a55bc10d83b303a2476401695f1055e0b0c074835104be04144da80731ae612f40178762857f06fc27784ed0a96019c0a48603085e0afa12fc25f1a750afe09480590132122c04f80a10e9a3ee4a6a817b07ba0afc1c3d2cf03463fbc96d42bfa05a109c1aa86fd0e6a1cccab786b103a2096415f802d058619e468980e9072a49d43b141bf870e14f40df92cf1fde16bc1b0c6690627512425441bf89da13bc1b083870a7a16bc39380970e82109c1aa86fd00121cd439986b11802060c07e83b5261a06fc1898c03808612aa189c3b509d20c4c202817486a30d441c74c018dfa2a724f7c0cd180526c60d787a30f0650fc6938d61063a3572393d2890e4e4b3c7f784aa918334ec1b447278012109c1aa874113de04cc2c886fd0e66265c358900900ca02f48da81af0f461e0c13c85910266402405e94668cf75abc3d1427984f2041a1b4cd0727b619ea1b0c4ef09da00241b483870a7a16bc4d883612926528c39392cf0bf5228e18e93008e4f02742a191cf012e0b54213835509de13b437e87330d621c9c0c192dd076a03f48358175080a47a2393c42706aa0a2413a83d90e4d100e6b9922128ae39421b0c4ed09de0da41c3853d0a8616bc4d8809d05aa109c1aa86fd00120d841c783971dc21b8ca308fbb043608cca21840329690d8627684ef06d20e1c29e85430b5e26c404e826306c24b3c7f78403104a03448b58d731c8238dc1a193108807109c1aa86fd001205ec1ec8a9d03461cc433593f908621ac412f91c911460cec1518d7286c313b42778369070e14f42d789b1261a1d0416a842706aa1bf400487350e661ac454e8183076a03f40df831304be100c1b095ff2886589c45184e92096230254ec42706aa0a2413a94490c6926c63a0842706aa00244f789b10ca65ac437e8a9c93df0e3c9f286e324760f9c80449b1a512097c16a902d13624b3c7f788249363109c1aa86fd00121cd439986b1132e060c1da842706aa1bf4a68843109ce4724aff9580932f1d041f389278dfa1ccc1d486b0904b228c72d45818e624b5a1d0c34310490e1e3a684ed0742427c97d86e10a51097e068825e86d300241b4821b0b02150c1cb826301ba388c7099493044a37e2131c21b070e098a353c09d00d1160610d86a70c06388a1b4c4ef0012249c2c085af0e820da46b58e1b0d0a114484f8e1886d30da44cb49a784720e1a4cbc0dd20120a04138842706aa1bf44cb4581924e4f2c3a687030d4e387c6b58e1b040e1a1425e84b70f16211c2c046a781ba1a9a493c0bd285613bc00489270b221d044d38e1f1ad634ec70d8207251212ec3c588471a1a16040bd8e15223a57ac85093f8934f02f421383550dfa00241b4900904e20a044cbd44925ed25966b98e371c0243f47054927817a1a9e1d0874c800b001449386a68fd7088c11387eb1d01023603690352e2e1e8c16b93d0800340b4000812f1c61000601b80010d4e395ca1580d9011a3472353c7610eda11f4a26800b2349023603687610d4e1db416b808c8c3f187c5ac47d98fb23c2a493c76d2615245e3ec8685122e327a3e9c7eb0fa5245e34280011b21233601d80371b61228e97784511ca5225e0e581ef10b3174435847eb86723a723ecc4551df11f4e1128e7a8f13033c6c68ecf2a123d0a3b9ce31019e368c6e98f3e86330c6439cd1171519084e37e944908621c9c31a802b0456084a393c6fd289210c431a91c90e6a0db21b4c36903cd1a9e48b910927bd19e69e58e5a8c0b00ec01c8d868bcf00e401a8d0489bf014c02780cf044a3a3c7448cbb0b465144a344105806e04121e9c041045601a213cc2791af60c7c6cd43cfa4aa329a1cac4b5204a1144a218e5286f7269c18d831d1bf90da66fd86fd02f609f4175928907ce19ac158956d2ade26721acc359097a0da418e8cd921ee34f21b4ccbb21ee34921acc35906d2368c1038d3d0f061e8c0d787390b46335a1b4c22506f60a8c6c243598d0a0d6418e8da11a123284a63803522250d663428c9d1a06360c23d8035181a1d72183cd77040e1e1c3b78e691a3e531c65a427b9d020c6c741427986360c746be426d9ace35b418c8d6e84c7086c009928483cf09f4175959907ce19ac115825107fa0b4a0f2c0d5027e5caa0b2d47124ee3292082c0351a01025603f819b02e902060678e2280d701b4a814015805e041c3c3806b002a382c6b9910f1c550056403876f08aa52e400a8ca880d735c4714910f1c11017e22a8772805f04d4099812b1ad9008e22a842c803335c465790291a31005e01e89ee802b11e480e948c80270104034400980320f7c1958dfb001201ac00980e300be008c0c38859028a005490084f30d4e1abc26e91f70fb20cdc2188069119a120c01e87eb05e20aec13d4015828a038c2d88cc5248a070c7708679031e5324a7b82f080270064009920109e6137400b801907be) (q (ReplayFast.packedGroup 6 0x3aaa18cc3191b3e0d046c4431986860d2c75042c393c20b0c4f942e18d362672161c57913f909e62ba857b13ed06fe0388e6281ff03fc779409f8b9e44da007c1bf0012003c0a493e51dc20e3ca519591013e1d3429e85af0e7209b6ac394fb27f1027e0a486c10e824cfa007c1bf001209b4050809f01324bb4161817b131253e43a685910a8616bc1708db927ee086c87a819b286e0b148508175004e07bc1b48133001e56ec13c400f819a033c7658e770632003a1b4c17b00120da41ba837b151a445c3378e3686f705ec1bd466f82f638d460c8d6e86eb034416f896486d338543938e1285c305eca7c958f0e990b0e13681bf00120da416187410cd2060c05083e7131242ac84493f885870da401e826d0132028423a81bf0dfa1d34360864d131213e46fd84d91dea19a423193f705c218d424882c3039a12842a580670252180c1ba866f2d3e1e8c3c18207287e3592337c0cd1df23c049878de286eb3a7430286f1204626d416f82db14050da613692ed03420da41ba85910b5e1d0433781830012079c09981d1035e1e8c3c1943f040e358a337d2211cae32fc6e64375834209b40df874d0d82535432683dd09f213643578dfb06e9123e12f89a686eb262404c86fd0a96016477a90c50cd24fdc1ba824f039a0dcc2044369834209b405081bf0a560da4247853d0e8226c433748c1819e00dc09694b9295d19be004818307860f9c85584b5118219bc4eb91650d6a1c244558851188526c625a80a12a4e0baa247c4b50e9a19348624369896a0684136809f037e1c840048105076a11541b485430e82098c247825f005e26d2247c1e703050da625a83b508aa0414050874d0d8213e401784d905c2097c60089b505ba26ca170cfb90a9509b60df800906d201dc06992892856096cb51874d0b22150c6dc821b04da0b840bd813313123ffc9fb90f5033650dc14b90a102ea03a420189ef138626ec4ec83c71db9100e067950a872b37bc7d083951f390b86390836901a650ac94496a30e9a1644136848f05c2060c1418133035e1e8c3c18207026626c2170c0cd019e376c7838f090aa61634424964e84db0da494496a30e9a150c6dc821b0b22096c069942b037e00245c5840302f60b844d391cf046a2594136868508aa38d46ff90fd1c11306622a868485c3306470d8d731c5638dc16d831b262228ec1708343058a390260cc0d109763854709831b14f5100e5c5836925125a8c3a680d3285606fc201426d9ae235d4136847714f5100e94480d300ee00f437e81830baa0a0c13a90f9094e100c60c94bf134d306606884bb1c2e35ac7108dd11c312e2e1b492892d461d342a18db901a606fc172848f286e1dce4c493f6891f0da4944827d03050e562a9858c86d30e54247853d0a8616bc1b48b8b026607440bd8591001206bc3d187830cd212bc255846b0e721b7c3b9813326260ce413cc20704f12e2e0df8395091e16bc1b4825f134e05ec2a18669095e12ac3b9c773013a519496e4773ad624022378ce131ad65d84703436986d2060a2f3c0370bcd0da624785af072a30640e886f1012e027412d81a10e82150c29e827507b20da433484af095611ac39c8043198a1b7c967821b07d21dcc8e782cd081243241b9477380121dcc5c5971f13b226ec91889c28ee71dcc79b4c198de2027412d848f0b5e150c1ca81bf0e42041412f83b504c6060c141802f134e26d48e784550cab382c7158dcd0caa3802378c1a1091e1d042d78591072a14ac60c818303a200241e183e702660da485581af13ae45943d186b50c761e0c38488ad1156449c42886f098871bac36789ca8de3459431d89d70d6a41e42ec94c10de1306624785af0a7a30649678738983330640c14c39839e00b260cc721037e123c2d783b5072a097c08281a10e8214f400483e707f2269c255902b138e30646b98d1b1bce373260cc02f08aa11dc65689b49803371c68a8d5f1c3d26d63b1868501da356a4d3d025205a4bba247c1bf0e9a1b04b51848f02f613e4a259008932f13641bf448f8e9a1b041c081bf091e4b3c37e84f90d5e1a8426c91630955123e3a681bf0dfa1cd4b5186c11bf613e426c92fb228a1c4c0c1439581ba50ac1ca92cf091e5a8c3a6853d0e7319a42578679ad8212aa247d59905d655fc115866b00f60b4a1cac0dd28561cd439983952d461d3429e854307a6269c24784ae8c0b00dc302448f88d64c4a243ce2d1c5e372495d8d16876b393468c8e4b1c924aec6e543958e6a0374a15968686ef03340678f0a83a3033469d41bf837e10bc04c809f09de13b400481d102920ddc21383550dfa1ccc1a886b083a306fc976842f091e121c04c848b013e0284213835509de13b437e800903a214f42a18395259e3fbc2fd8679007a0af46dc92db034605641da802c8cf34b3c7f79630870f275c4d689d0857f4b3c33595872309074615f81bf085e0264245809f014213bc27680090e9a53540bd83dd0cf214fc1c384870916109c1aa86fd0e6a1cccab786b103a2096416184ae8cf3122c21383550dfa152c3708899290a585439a90c92ade47640e882af058600b4074813311820334a36408181a2020215fc1bf085e026404f84ef09da002497682bf0a860e541bb86788e4f0c6c39c4377871e0e5c77086e306ee016c8644679837e002427684ef25da) (ReplayFast.packedGroup 6 0x1b8c86486b0870f4b9c0c08fbb17950dd600081430a9616bc0048263259e0d8427783750306065c39c4375a59e3fbc1ba94fb084e0d5437e812317964c7c0c0873115390dd61f3952d20110d86000842706aa13bc0a18d4f06b314f43a642778c764e040074263884e0d5427781430dfa1ccc3b8931f12b614f428d876b1d0e06740c093cb0955020658e84b916b1003e35e92ae80030024000800f029208cc1cb401b9aee11ec00d400f8102003c3b941cb84ee0baa04fc6c12d4607c427c80672679003e3998735010200040078009013e164429e85af0e820c9c170833906e6524c00481810dfa0ce4ac881cb03361ce20e5c00903020eac1f382770032269c0998339068209cc20482cd12b23a74302821326f904160f692c710b1027e0008081013e1ccc39a800f0dfa00240c4834103020eac3a686c12d461c4c27c80fd275e251ca1084d909b605d424c8095080e19bc39383b6813f08c404f874d28965b6a040c001001e0024a498189020a072c96794851fde0ce474e83590032020409983610b2206dc3d18c1504c650f21b0c54b00ce1f3c0f84359884e0d5437e85af050a152c244848300ce19a40f6926903e10a162d783be8397003c0c08189084e0d5427784ed00021bf400487350e66249c96b80fd065a10140e589b1050a5602082c42706aa1bf441082770462035c9d781e905d646d4127866b25ae1ccc1694019820a0062109c3691f12113c7be409f8e9a5a8c1794015844e0e82000c001002a00249e0838e802b003c0c480090002528c0a493e51dc256440078015071e561c37e809f0a7a16bc0c094370e71027e00494a30292431c1c793e50e9a152c36096a30e261364a30832906f6304a00ac1490dfa109c27684ef06aa06241c793e5072e1b8ca30805b0e7e48eca42861b0c52152c82d874107cd0006109809f002a4b3c00087410b5e14f42c8800f0dfa109c7f78355064e06041b0815d07b20ec41d792d70e62257c1ac43618bf61e240998105036e0dd43d1878321fe00241f3825b06c10dd62fd8c1486b3109c1aa944923650c1e09681391b45020e06b801705ca02ec012808305d31134b6f409f813e084e00a8772813f005496785fb000216bc29e8591001e3fbc1938181013e04cc109816107b20ec41d782eb0cd62654174838b1a4e0d6460a409f801e00040c083270a7a00549678fef0bf616bc109816107b20ec41d782eb0cd6265404f82e985d2074c7c384a88427000400783270e8200241f3827f04de5614109401b8a1a006a109c42706aa1bf4a2482130b0218d2073c7eb0fa5001623e8004802b1ccc00087410b5e16440078009064e0d040c083ab07ce096c1838015020a039c30194bf0f86086c1ba8387079e3ffc04a80e92a150f3e082813314ca06bc3d18783040e53046c043878266164425b81330bce06bc3d187a70f0652e410381071b3a0c746bf437587561bf427684ef13620e1c07e809481cf041409981810756150c2c883cf06ea086c74e804100d2039c25bcfff012a03a4a0943cf82663cdc7459739036d0dd609981b7287a1e8c131c4b7122d04160668ada802b096c0c08015033601fc3c486030bf652fc3e1821b0bbe3ffc9438175213e03a400c81051c5638046b98e0b063a0d145ce4105805e04043c3876f020a115425b8093195d04163428763007235a200ccadb01a20324658401584b6150c0738263013e52fc3e1838706ea04141c58019002a081c34283cf0f0e115496087b11c56076c7004387ab1e427a183c0010e820024007832703020eac1f3825b0b5e164487a929f013e04cc1c581af0f4643fc3c1830706c3081c71e43079e6e5304745409f860e396a000c74d2d461b04007809f00020d8496785fb0a56062438983dd128e109ca4288251fde0efcb15866927ee3eec36483870172234c066890120f226b45638a5d07d62bd24a3c4f928960ca2412c00f013e0d849678824922f1e0c60682071945234e4a38ed3063a39ea412c5fb0f13380c7188e23063a4ad21b0c74d2d461e22000c09f259e17ec007874d2d461e241b0849900025a8c96785fb13121cfc335837b876e0dec6ea4361ad461e2496785fb0a56109ca428fef104a0d84973873f0d920dec4694361a59e3fbc1b048d396ae26b45a847899f721e22412c5fb205a020671188250192020465848cf804a560a3c4c2eb0cd61cfc370854a86f70dec7d085971f39027e007874d0f12027c30185fb00ce265c2a5478987ba0622382c9b705ae26ca26fc57518e10ede24c88d31a0e2c52000d0251c46393c65a8d77147e00021bdc59d0b463ec204fc74d2d461b043998735001e1bf400481891bf606041e1871301fa052ca10899d013e13e426c84db289605d40cd95e9080a0ca424c838b0e72269cac895f5076e17c422d84df1baa5a6c83c837b0b8a18e432d82d71432282438288ce89bf04cc785891709be1e2204fc1811bf61bf4a1080fd001213b496b89b102ea57a420291d9013e18d4231843093634d2c2b5499d9bf61bf487a82eb055e383431a958109b64bb44b2d44909f124067b98f6f2a1236ba0b4cb3d1696133c0b447279baa1bc6b4d837b05ae286c51588ed143d19be3788dd52d360dec16b8f7f20950dee5288a4d11da29721bacd73193634021b4c45112010d0634b8dfa86330c647948dab068a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c00d86c707621ccc4ac82e90b9a56441b482c5286e060a1b4c6690dfa0da407e818285d300041428213003614ac39c8b2d04da0ddc17481d507c20cbc53e43b18002006c29593f70d461b24596833305d20f8453e43778d9e1b443668ad086d312bc39c862125ba3e1cac891cd06710c9e767910f1d350c665878b250af62cba174c66f164d084e00d832712b5025615982f08037006c2e785cd0c56113404a85af2dbd025600d80010b9a267404a91e30c561aac050856b16fa320a04ac01b06aa02542c885af179a320c4028c78812b006c312869f0e7e17342e7844d000218ac7fe854707be403c1788087857205c200dc36902f6256c00d86512b09006e00091bf0002021c4c2801b2b220acc967401b92b60da41ec8001132e0f7c8248087130a561c4b2821309ce16cc01785af0b22096c22680950035084e2d98001130a02e47064095812a033c42c4095835e1e8c87f94871c7a36ca043c95b00020f641b480630b5e021c04a84e705d2198cac892cf296612ba04ac369076a0da40af8159010e0ddc1ec895b0b5e1bf43348273012a107496740958b5e16cc00c80010cd257fca4d89a7132e164412d84af2dbe02548088e9d04260c641d887e71e6d084e74e8019005e06bc3d190ff0f421e3471e80eb1182042c79783431ec504162c8950a810f256c2d785b300320ddc1b4800107be0f642438105132e11b40438175004e07b2082c627132e16cc2d795ff12ca526c08286df2b2257a49a841058b2200bc3a0815f0c4e57fc4d381af0f4a056421186330c421bf480286c7020a1ccc0d384a7042626c220ec095095d0e5602c854886ef256c2d7800108390da61b48001237d0da64ca80a1132a0a2413a827d12b616cc2d7859100021bf41ef843706d21cc436f86352936039c2a4814308d6113410988cc86d3000421b87410d8e16cc2d786fd27ee1cd43b886350a9204a40a480e70ee60da4afa84a5034227221b4c5910e420ddc0d787a10f4e21242358395089a0da44be87a91ef211dc7c647738b6616bc3908773094a1e22466c02f0ee60ddc0d787a5119a1d823b9c02f1cb639a43b98e4e883b523c21a841d2dbd018e031854893633a743028760933b18044cbc0670a9126564ad85b3030125664ac8985a4a21522273c4e7119d25960a18bca92b700042a2495985660ae4ac88738928f0ca424c47eb84fe44f2073c0e70fd63b4a493cfef1311245e11c80169203118ca9148f5845626f2469c4db09ce4bb4a944859818e33b2412c6212411006e7368cb51cb639a400d8e529043186cb1c47d38d72222cb9d47cf87fe069a139c27323dd1f0e96b84988ee3050c3b847899b9e396c7348d1f257639b23b9c4771ca64c3c6e7472784ea55bc54e46a78ca21252342c24327cd10362068a2a8cdf18e435b93772d15195620c8a56881b28342f58a1887431034515438b8cd60b3213dc3e104f500061c580010b66051c0e180e301aa19a41d084d90e9a12bc8a586c112c918a62ba8b4c8bcf2a6454885771525160655b84b9157d12de23291c2891329dc1e58a0c890f1884ae5448389622612212c4ed23d10f3e31d863916c50d661ac82d714550e2e00085b30e9a0e8426c86e1071650c436083cf29f2101684f84f8879f0e8426c86e1000216cc3a696a32be20e2ca1886c10dfa002438983dd068213e444c94850e6a065420291d90c6a126c8a5909e874300042d991dc871700040a385b307164b440e180e301aa12aa1c5c0010b66051c0c9838a86b30b5c5068a2722062862141caf516d22b1c52e83eb264d098e7688dd71a564aec767423d82860d641c7409f826642f2000c009013e00041c786e306ae4fda092c02d1dea109204fc009000208f41318125050614f404f428380120494000823d04c61cd40a1932501ea0e84903939f05050e8600080f50012049411e826307fe0a0e04f87410302060c14183e6847b0494004823d0742027e04f874c876b050ca7d8bca874300040a1842709de0d541d094851a9d0e86213835509de13b409286fd00120e840c08183050607bc44b873122510e86213835509de13b409280010286002407a815d07422f2c19688988743000411e814306b304742a5423d8ee614f409280010286002411e8bcb024606040c180272e8108f61a0853d0002050c27794fb1a9d04961d0835900020f3c1ac823d07421cd400081430e4200242c8853d0b5e1d0499280e901ea060c94f8603297e1f0c032821b090604940ce83ff0769120e07a80e90b221c84ac3939f220e0ed61f3825b091219541da825f1a2611546738486847b000411e83a106b20f3e0a1848309b20f3c27c448386821dc41e7c6c10e9908f61d087350002050c00485910a7a16bc3a09325004203a407a818103060f3c11e8125033a120c72d848983a2542a241d2752a161c847368e691b9e4aec68f43cf9782079a11ec03f06ce4e7c11e86a707cd0efeb4f83b7a06e50fa1d8cf37063a3a2a1d0c77306b300040a1826306b21d041c5d4850a950d660008263259e17ec1ac4387abd60574995437594f229dc5468a8b1476235c53d436191ea384a1acc3610002098c967814306b257ac0ae8181034a48fc12a90ab05d62f8c6dc435986b20024000826309de13b40a1854b0b5e0dd42138355007e1bf42178387013202841f381831796) (ReplayFast.packedGroup 6 0x3fe4334831322ee152a041c0790286085c00d91c50dfa028ca2980df0a923fe4a2d866913120e540418a9d03050b16529857914bd028e03c81430036028c2de854a814701e400d80a3073a481a051c1bd2585020e9448b99014501e610b833701ba0b14393801b238a3fe4273801b1ff21a847ee869f0d2619a410b833701ba1c9c8e286fd201a020c0bd8079247a0a04138863508d61752041c33700360b143938083081216f2041c4f701050cde1628727042e006c8e289e11ff20cdc273c4e70916130c4c4854489cf16f449392da866f085c39382c5066e006c7fc86a11fba1a4c4f091c5081205ec03c871b0fb23fbc3b993f9216e139c21847d9803647144c4899d134d1dce7fc86930e361a847ee8669238a12cc23592dd204e1756a9489a68813006c7fc869f0cd2516c10b82c513c21c9c37e840900ee1754340440980363fe435182c5030613dc2c886e30d3e19a4a2d821713c21c9c8e286fd1732028c2ea918b04ea10249da94bf052e1f6219bc01b1ff21a847ee91c50b7a1ce497f92891f6a539c13c42c5842e006c0a3817d058a3fe41ce86a3066e0e3a162c727042e036cafd85b100360b14041d1c50106516a162c147003647147fc82c506273fbc4c48548858b1c9c10b817d0036036c0bb95fb0b62471439c945b06260b14a5f8df701da1fe47618f611e8e43c46e2472780361c9c8e289970ee63fe4a2d866908c6066cabb93c3124f249c2a247738ee6060a4cbc21702f61dcc393801b042e1bf40d081a3007a01dc1ff80ff1ff219a423186930f1244441f38009230215124cac5bd0c5e49846ea47738ee605dc10b4939818a034469c4773803626f48e2899503511c9e4cb87270036085c37e8939136201dc9448ff928b619a42a2869f033616f42ea8183093a1dca4d8c01b042e1c9c4cb8939238a068403c815f29ce26742328fb4927324e47fe49978e4e26c24acc0cd077d1c9e4ac801b042e1bf4a2d8341132e4a240cd8ff90cd2060c393898893c324e497d4959803625644dec19528b5256600d91c528a61ce2398c0c7011d085e4ac801b042e46044ac87310036085c37e854525f64eb41a086690e7a26f40c081890012465c1d592e507cd26f600d91c50a8a085c3348737131226d67f7962a92b3006c8e2821728a647744ac898589323fbc8bb494783c20922398c7310036085c8c082170e6206040ae8189003647142a292fb275a00241f38651128e3fbcb15819b28b50c4e33494530e72035405d802508de5b72041c73905720bac9288082842f0c4c10b801b130a27224d3c9dd1f691a063408fbe930b3fe4350869328b606240c083ab1309265e334801b238a3fe44c48fef289212ca4c2c4e72a510c4e0a383130a9113fe06484fe90b303240658f0c8627514c00d91c51ff219a44c48fef0625085e00d91c525d249b44d38997042e26744c294a5136a15142c885490252050c0c0945b033613ac42c81af0f4237146ac8ec31e8e0d1416849b5934e26c60de8544866f0ccc8c98336934f006c7fc91c513123fbc4d394492785269e00d91c528b606044cad45312b7065439c4731837a4772275c73109d525662d892e688d311a46df48cd9eee37145e88f468c5318a458e48599c4a34843f38d791f0a38423f3ce331af20d1470847d99ab237dc73896bd1b89026e04d80ff0f111f0e59787a98aee2c8a39fc1cd04210d861b0873e8f1319443b9c2750c691dc609581351b491cfe6b58e13221e381a398c0cd26050cb6196818285231944148432d830202841f3425f865a0f9c124c65104920a3a0e8c1d104bd1b1e0618f848cc7288c1e58a828bfb51e467c45479bee0efc73844f7a3e6152a26fca7b162e2b94b1f8a1a88d304b467c808d1aa9119642e8b2e884751e469c431986323e7a1d8ccef011a3542161c06d1cc509e6161827913c615dc4ef43779baa137cb4d4335938e12e44e7427b89ee02020b4c3410f85006e000801b1391018e66094791a55006e0008063066a19a400d816904f6066c03c95770a8909ee00d8169066a066c0af815d02b2000423283b103120f9c757832b0cd212ac25787390086108c771900a82d30cd40ae800108ca19a400d92cf0e7e26744cb949b0d4605a40bd833303e209ec53e4169800219a4232874d0b5e0ec4a7d833512ca069c05c92cf02be05740a5852b031210741e18168866b000419a85af0a890cd600d8995000219a4234928908c612a49d9801b132a00041d88183078619a4234928908c612a405c80b5007a1194a7d852b03461ccc1ff83e70656265ca4d8377237e0cd21bbc02f06560c540d183ff0e6619a423184a905d611d4a7d86fd0d5e0c1483f83b50422106c22386370bfa0ddc78c85471c450dde1d0916520f20ddcb4586b7232a1c22317cdd522ca15dcb4d4547985618bc3ec87a888d30ec4ac981a0866b1bf419a925722c511963a08544883b12642318433083612a21f0c4630c9a12521dac1a1007a02d407f86b1292e18d21d8c5b30a8905a60b48b29165e21749c44395833250ca193c3271b2d01e603c80a286d330cc197427b87ce09ea044c46901110cbe30e862b0921084e1098332824b1194937812485d30ee40b5917e842746bc197401b8426028400d40ff8d5a1aac07f4285a0fe0cca00dc001132e526c30180010a8a1d042d98285072a)) (q (ReplayFast.packedGroup 6 0xe040508093275a01e423a93cb0ae6049425080b902d1049600a81130702028404993ad00f24f2c23a84850ae6068428d911902d1044e00a817d034e024c03c84fd022639ac6fa80ff026603b42a681ad02861e84b418dbe8227024c0898079034e049400a8573133a02e44ca8988834f04940498113002a01e42b993cb070212842a6912d0172051c23a80a102d23ecc5688f1a82d318bc71281331361044e00a817d01260054089809b0c9a1c5c349869902d2118c24893b7273105a62509398822701e408940938e9a2e2c04987110e261bec00a817d00f21d2c37095e9024a026c1b484632dbe4e3433487890a3614541da412580f200540be81138226068207fc0cd019e3c1a04dc3e52511024e00a817d2796024c26c96da8127044c00a8079034202e403b84a1094600f41c08475090a4f2c38986fb0786026c07f942d07ba09640e482c121021d2c592826d012604941d083590ca904967678e79063a0c9a049cbd1075a165c1b0401581261dcc0d3853f00f215cc0929307037605a4124803d032a0644034872720a208d413d8014849301e4049812503764c1c124903f06f5092603c81a70a7e1dcc0498125260e136427e837f058617ec0f7c77100e636d20b4c09300f2069c3b9812500124c1c29f84d90ae61bec36094e707ba13e4218909f005607bc0b494310dca17ec7da8df719fe13fc07680731b824a6c2238e8c82d3047428e8424824b024c3b981a70a7e01e42b98475049212c497390b3049a049401e8195032201a44f087d920a211a42fd822f263a2b42092c1a70ee64eb426c824900f2002424c842f09de08542588341011209cc9d181a91fca147428d811902d20c3c12f812484e7092425880790112069c29f877301264eb423a824d00124b9c859849909de15cc2ea8273051e2b44318428f87b2139a139c3fb059a0f9c19c8482849b019405e86031f6a37dc67f806f011e03b43b687690f0a1e6495e8153026a154c7a142498ee6069c9d68093068201e42b9912d08c60024348824d007a02d425184a1032a0644a1889e10fb21a4c34e86a315a209cc1248c92849b4eb40048691225a038c23a853f0ae617f4318862f07b20934480865109de139c9d181a900d2146c08c94c9024a078414744e789b2064c20586e917f25854a1884e7128e01a2348d05f07ce1944123828f06721a42466c6c10e2e13e4a24861b213e12a23b9cb8b034d14a6255851b0341101637093f7033a50c21bdc4ab0a3606a20d3d2030127060403cc17b00f20dec0cb81a70a7e024c36093ad080a50c437285fb20a1024e0d38079032e0634017837b0336278c049800902ba0f9a049c9e1019a06b43d1878313fa43fc29f84d9007a096c058837f00d2086c04984cb0e4e167464b84eb926a4df2049c475012617ec67f41a7abf201e41bd819b032e233203cc17b00f20dec0d386c1275a1c5c30d86210966101626c8404834f05e403c837b225a13ac0d38199023a1dcc004815d07ce096c294477393de3c6a294ca3f026606b4b858bd90f422b3c8848ce328e2351a0d3c4eb09fa0f0c0d3802f058627dc1f481ad0f421e8c424878313fa165c5ab858f277e22dc3aa8b590d6a4aba1d8cb7d058501e60af817b2406044c1bd95f91f6a0dec03c802f2bf247ac4f783b10996444432686930d320ca49db852880f305e41bd8078858733e46aa8c011b7d01e627580790332146c3b98b7d1cd6355467c813305851dce275847508c6265c31885fd02e204cc317825b17c501e6275877308ea2df403c4773932e17f43b98597164930067f3888897c706b45ec87a321fe024c64c82a119c52f660d696a70f42089c8848cdb27be34fa5cecef11b320d0c76a4adbaeba36621bdc37b033652143a5437b82f20dea247c4ab2ea244e21bdcb8b173a2b6c0cc84ab088a112c0bd841d086a1d2c3a685fb080e0f941bd848e97a30d645274b9d95b6446c2554b998e221d3256dcadb171700043a547018e02488a56dc54d23d61d2c3a691f30e2658ac222843302f60ca2243c651090e125a568cdd52e221614b4d4a9d91122a463c687a12d3d29960389198883b4b9c20e4a3f9a4232dc80d8e4693df3b54712813913dd27f61038dc293ef348465b94ab1af127be2758cd31a723c7c712859721ed0ec62758e7119fe0ec423d94791ab1278e7198d7917a2391a4f0ced51de226f65e88d989363379478189a7a61e3bea4ced4e701422df24cbcd2128f232da4c4cf0d1bca389463d80ed0805249e72e89591be123762d19726877f39ac1df8df48ff307442a340159e823c6c6df8f711bea005474847719bee33fc3b892bd08f6032c5ec47d99e8a3dd45e88dc28ee7355ca3c8cfc8bfb17f46aa47279ed23ce45e88db48bab33f47d98d57253a3e8a2a2d3450bb1139e021802d1dea106c27c447989ce3e6c67a84791f010b06160902089ef418c836889a89cf139c672847719d5139e23d847d1ef511a632884b129260a3a173c2e705ca01a21d6ceff1da2378477b8135261d0c3e21792d7061e0c441d680890059111e2a98595168508669a88219060a0cc2126c46f049910260219441088e30e219bc6390c7e2892189c9c3136626ecb1f89d0842f03648cb40a384624524637408d8e361c7434988dc810704b404640799e3611a4735401b803601e40a191c50106) (q (ReplayFast.packedGroup 6 0x9ba041c015290a1d240e5803d001214fc28d808305ce0eca041c015055e52143a481cb01ae0bac9fc80bb0106009421880a30225072e29f80150956146c225838881f700bca428749002a00641578087039500be00a8019055e021c27e802f0a7e00243a6912d057a0ae415984ab2102010c28d900d0756102a017c019010e005413e87490e6a00bc89282b9286900be043801904fa1d2437086fd0e6a2e6400a82af005e4ec4257848f03ce0ea407d818084fb005415781cb8146279a041c4630d4d00be19587490e6a1bf407f4019810e005427e83b101ae02e417881cb05d6086c1158237047209f41ec833502f2057c161802f0e9a006404180a3245a244c30284fb26f90cd600a83b10172035c17882eb07b208e49288087066a52143a6837f032241421bfc1a3023a09be051826e866b00541d880b901ae0bc411b822b24a202d401e819d032a15343a6912d06fe0cd41b99431088a43221d8c0870956112c28d8015077e05ec0af83b10a7e2e2c1c443b1810e12ac28d84fd083a1d341d843bf810e12ac28d8043002a14a40a3899122d90ece1f3835111210eae1d583b2866b1ba428e81a31fd60dfa15ec2eb07b2103a157c14721c109fe7dc854c84df29047bb40a3a4c2028c4118e5c814716542d18e6e810f00548678463010e028c326826f290a08f43a5911084df1bec1378169855e0aec31a40a39f7248ac9284087802a433c7ef83bf04fe5214043846301ca12d415e803d0942128c19a81690a7e00245fd943107a6028c34e86a31db61fac31182eb07ce074c05b83c102c200b20b4c3c302d10cd637290810bee1c6215ecfdf290a1d242318015078610940b4853f071105a619a82d502d20af44ec44258896199425943bf802a09fc04390cf08c6109425084a30172494417583bf0a991096b0981a88817371473884251bed0efea18869d0fd509fe00a90cf08ea1d3413f80671f7249449f6827d25ca2f3ca3c8bde84ff021c13f4389a01a414215ec63b1db226aa13fc3bf20a1021e00a90cf08c6146c04386fb0c9a0f9417582bd02e109be1f282ea847b1b042a64087802a021c072814307a600fc83a851b0a3a145c867846304de4ce411e82eb0cda05c405b82b104fe153400483e706a21c04448427f8d2a1a6c3ca836f282e060211ec015047a433a137c015219e118c28d911905d608f613780a104fe096c04394850e92050c01f80e507a64174647942d0479021e28d8015219e118c04382eb07121bf489687350fd50e2604382eb07b20e2420743b387ce0b9c2074389823a44641bfd09308150cd632c865714010ca62289042863301c40194313882a113c21f4215a20a489a0f7c59d035d04967c395a88137203421f40839c6635e470287e7063a496203cc6a913f500561898c8d002900666458c87179e306c5f78c4918f900561df801502f6026a00ac3bf010600640a180790a9a145c18980151f6a3edc04d81791ce2165c09288cd04f104962b59449022732f458a409b862601e400c8fb71f6a4b4428b80150ada026ca3d84aa813737dc2a98e710b2e27ca041c019028601e42a692d10626005404180150765020e9d681430a3a145c01f8499042a13bc96b931f06a2047c49e8c37096e0f9a03cc3bf002a0c4c99c8fb51ce204947db40198626005403c8019240605f40a395fb02f2136400493e5065207ba00cc0830626005400c809b0a7e044c0398dbe82273f7c13c409b8032020c03c8313002a0cd418c4019810601e41df8313002a026c00c817b13fe044a00cc0191ce23ed41bf8dc481370e240bd809b0ff10e2621b8cbd161d020e03c8313002a020c901817d028e57ec0bc800900ca4f9430181ef83de3ed2041c3bf00f20c4c6e280830a7e01ca1bfd5091f6d020e00a831301063ed41bf817b1fc605a21bfc3131b8a39c400c84fd1539020e7388fb5275a279c2d18fa480f30c4c00a933900f20e0426580bd28960364041832986fe577a041cdc51ce23c8467f80831ab101e61df831300f214fc828407980f20c4c00a84fd1fbe05a47358f1b0712033454840798626005427e83dd07ca0f8c9d6864d231e0efc8f592030a9a3f7c03381f100f205ec4678433065101e603c8e7112b237da212d2911ab10efe2fd83b58c0608bc8404389911236fa189c01507121d2ca4283e90e9a0f741f28312875b03040d7437b8d6a41c2019c0cf00650da6357896884bf04cc12f436187be13221acc0cb2e6108669028218812b08ac04a41eb8c8207aa1a8c309187d0cb60969160864f18fc61a4323844a2482187c21d25550b0e0cb96d0858304ac087428f88d649ea0eec21d03b909ee09f8ede84e711ac271426d8cb64cba03ac6b900e9097e06390f6849b195c32342498dfe422a0b4c16913cd08f66ac8cff0d8a19d20b4c9e50aee27aa092c597139d044e7da8e711f6e37dc2cb948081ff12ac24784af00863b8a03cce7d15b60c7476a4015802a01e407f8149001208f4a2a905081ff0d0426c8b990e96226419183512909024ebae8bee80f3463c00ac01502fa04940498079022639ac07f83be822701e40498125022614fc00a857302d2034c0d38989124e03442a391cf001209ec050832d0bf618bc128866707f60b2a0d3d3ad013505a603c8529024b00540be809300f2049478d8df512b239aa092c0150226) (ReplayFast.packedGroup 6 0x15ac905939d1905173e86586a50c8e15ac6098a351649173631280430c5600f4259456b8b2217342b596f50bf6173c2d78355182631fc02284570d2a5d1427e90e48d2b0d5463f8457008a3224639862d8a0643922e7c5910c5a187c2e685fb0c4a18ac60984a92df6173a316c355084e0cbc2e685fb0d4a191c30f8c7908ee2c3a2b5c62d0ad616bc64645cf86aa109c9ff8c7917da11dcadf456b8c561aac31685cd0ad6187c1aa8427065e173c5e2844d0a7a1192316c5cd0bf616441aa8a010c3e304c63f8c890d2a31cc31684150a0611d4772469586aa115c022974509fa507a316cc890c561aac2b58c7f0d4a191c34f851f18e6140c5bd8b8f0af22e4a30fc5cd0bf6320a2e8c69f0c5618b42e8914f1de63fccbb486948407080c30f4a359906168463f4a05922a23bc1e3894e82c7058c2324a018266501a4ffc057099527f68ee96ac93f7115c79749f79dea13d2348c69125491c1638289d493e726ec4eb837d137d27be11382231cfd27ae00a801a82df0ba40b7802c93d31b2c9b286ee933b2674b85497192e229ea4f3cb75151a0df4564495d8b1e2574426482593622094b7745258a4a279684f84f0892b12c424a8fed078126265ab89891505267636586d7158d0a2636586d7133909d613a82890c69278e1d08b6e93c311641e849b18d261a6429149ab947a2e4452e499d8da62b8228cc5192271265e2cc8e1c83a7536c04a81d287a7092c83b81d324a20f4a4cac6bd23a920868f18820908b1694422498986fa2afa4c2caf506fa2ab24b8cb1b06fa2ada4b4c459207920969058cc49043092c3278821104a18d24b0c74d28b525763bd947092b30764322826a8bbb016c02c839723c112b608b84ac824b0fbc09285dc928f313493f493596ce07dc52d4927899e160c5c049218b06208a489c6b91901243e37a8661048241f244fc6cb0d6a227a47cd69b1691151631c8544891f133c24748cf9632593458d48cd94fa2cb41be8ab8919759345a5964b2c9a2cf2459c3a129fa41e2448c2631d95222e8c48a348fd72cfc5468ac9169a2dac5ba84cf0dee171c63a47dfac9629421a7c1f707e219742e382f70daa1fac44594470fbe14341a7482395022af41be8b4a8e4f1b54393481f8dba22ca3fcc6b52cd51fae33083f105ee485cb3147278dae1c9a3f3ca610e1a2b2a3ecc65514b51f4e16b8a508cab195452e47958486091450240878b8e021a394c24507de1ca23c4d25120b91dce97389848ee3132499047358b12499a393c6cb15a51c6635a8b008e1b1b9c38647118d9a07ce32b95c30bc207cc21c89708e1b232c47c470b85f21f4a18bc8510d7218e418b8bd28a035944aa98326867b56e419e850089a31724268910c8e03554c33844dd89ba47d237fc0c5103e49da362cf5b1b52141c7af46ad91f227a2323c69f0c8d1aa635e92108d4f1b7417d910c8d3b37545aa46798cf242a234ac6252e8a12ca28acaed16b60fbc52a4421889a3fbc21044ff89fe164c28a46918442089c74f4683a3e64cda33ad3632121191e34b86ad0d5644d2318c9d9139627344e39533137518be57d857b160518a64d989d9079626ea304cee12595022612980888a2b145478b460586020cca2fec0ed054e56f22eac0bf14ca4e5493b4343868631b22e1c9bb13b20f1c4e145719172214445d9127177a1abcb4745698d7a0be485745479f5636fc2848f8e8a53033c2e145159e22168471044ff9e2e3c3c2cd8e1e89f733d4678859b1965139e0ab922889c71e1408044c98d4213c225bc32b26b512460608e6288e7299c2978a6286630cc49a486af08e615c20f3c24f03cd123e32c8ff70ad110962e286f905f2559c7e9441d883a1092241d09f264505ce0b98fc688d3193c23444478df2243a219c44716410ec61d8843288d31d2c38e44478a5e2cb2205ca1d07922b9a1d5c3ab081511167ec87550d0510ce7ab8e3b0b4a3d42212c4250866166c2ce8f92884b397c73385991cad1076212841c87630ec42d085a31e9d10ce7cd85a51f4d107620e89611cc110962c985970b2a395220ec5a10b463e52205ce6b1f56166c7d941bf818206fa1d9c0f122dd0eae1d583b2877f2a041e58a20876739bc2d08fac876338e42cf8e36875f171431c8fc08757164c2cb8e6487532a040048b4887132d6457683c7150503fe370832b0cd203fa1bfcabf0bd62bb21b6cb6f158a0df45444335937e25744e142bdae162bac55e816d16950ae65d68b0b02da2b62159d5e5091d0ac6200836c855f22ec893827f94de3f4a13ec149218d09be06f8794840718a42bb857b1625079e10182cc83972bcc2f58ac4824b436c6964113807a300a07dc3fb05d502de2c28fb281471c34304870a810f1bd4369919d2199005e57983ef14b5005600b861d002a021c8f1827f1716438a043c0172c5e1d246464083ad2e1c5a017cc2116b5005e00a801707ca0bac04180b9055e00bc5c580870146273a041c017005e2e2c36087170c42186c04384ae805f005c00a83e504fd0066a6192a927bd005e01794850e92005400c808701f614fc00481cb007a035c00b83d30462020c03f94cb05620b9c1f38161075e074c0f381248107005429f94850e92072c48b80d707a600f400490c701060db408980b705ce0f9c448825506a20c440f3c4450059044e15782eb07b2)))) (q (q (ReplayFast.packedGroup 6 0x6f44878a89000216e425a88cf151a2a2c35a94fb098629dc53d85792aae411c19e88ad02962a1c40d92cf270e0ffc203808b258a0dd2487c1bd20022a6c00d8a888b832a2c54488cf151a1ad4365872125e62a040de863b0cb21d1448788bb1172218c42886710b821baa487c1bd2c962a6c53f48cf94fa06040de85b915162a2426188ce91a71d0480048cf94f62a147ff86c103022a044508a8f237647f453f48a183021d049758ff890eb1b5cb5247c38f862c923efc47b27b91f6e28685031b6d1cd61a5915f28751c6e33496711fb91b9e34a876a8d9b44b400d85ba8d7f00fc8a9467989b21b0444c45d189662fd425445b3878a1c922b8c38512d1150e9c683ff0d460f74aa24529ab622892288c74125d111c64e395db1625109621284712c1e271a238cb0f1632002453d8b1116365a8c50d891d15ca2c5c17c83c50d72196436a81d9179227045da866f0a8a089c16f8470884b2c4436a87211636247c55b85eb15ca22845898589161e1c8458d85eb15ca0f7436096a31f86286c31b8b171632233c2b8933b14f50ef635a86cb2c110c8626c868285ef1b342e842cb8b8a21d2109c8430eae20b49e985ab0b4e14a4288418186420bdc5b786cb0d8214f459d91e5145206042d9852b05962d7c5a486b7077a2a244bb95ab030640240a580651542084c44a91de877b133c5b78b5f0c8a171436586f5077a1c2c57943bd8b120f74a7c8b1908ba243c52d83bd13a90bde19086c123ca14f429582cb05ee288450f8a2b0e6a289217bc2cb00120c8429e82f715162cf45b08b4b0fc6592a17bc1810596002419086f50e8214f429586cb084a19e41c785430d7e2a1459b8b450d720df448982f7099e16244a346bf8d96499c33781d914fe162454046798d96002433c92670cde0764917960f14f119e6577960f13a1109619086cb001206043a0852b0bd6150c21288b910a25a2c54286b90dd5150e5608b7b14ed10a67ff8abc884b0c8436581810e8216bc29e90632c9a0fbc7ff922f0cf21f7c529432183021d0436091e50a7a14ac5b98a2f16822ddc00486cf151e1ae4375889d224e48d45b242cb8d82234a0d3c6e7288106067ff86c10e360f749d691e50a7a0c8400d818115ca2bac5778af515d246ec57c41818a7a1b048f293ad0e360f74190801b0e2e18dcb3b86f903022ddc5158a8b16362cf45a58b610cb2090c17c845d0daa133c2e286be830314f436091e5275a1c6c1ee8321003659dc0c08a7f151e29ec54091bb1509060629e86c123ca4eb438d83dd0642006c2f586f90e2e18dc31183c30a5606045a28b65166e2b0436586590e4a133cb2587d90ba222ec4e88b8116b9060629e86c123ca4eb438d83dd0642006c0c08a1b144228bc8dd8a1e830314f436091e5275a1c6c1ee832105f2006c38b86230c360f0c2a192352c7e090c0ec96471792217c1f4841905aa3fecaaa93bd05960e940d3814b030206f40e0922f239e3a4a190c7170c6e1c6c1e18b6f12ee2c645798b5f14522d2459d894305f21ae437c85c50486076426786cf084a111c3b284290f8a1fc43ed915704ce0e941908227029a339a5c0c86321ad1a7e34f838e96f7076433746bf8d7e4d9a3eac45908a2115478a8f031df61f543434773898647143b94b039fae447c91a4b01a59e52142264afb818a24b233cc70d017219e2570d35715f12b6e1e38a8095a70cac9f74ad182ba573a54ec3ef14a51ab62b28ae88c931924590434d8da20d32235c46b0d592a4631e864b145129be831960d14b5299e26c95ec94cb274c4df81f7136d0116022920c8a33011428c4275808a09d23b8c0450ee112de02284b682d301140b4426f808a09ba531c04528dd01e602280788d0301143404a3f808a4c8251ac04517d50ade02282b6883f011420f4a01808a451249ec045127922a60228c3c86a701141a94899808a2262347c0450d1d1fb60228fe48fa701148584729808a41a236cc04528411ac602290ac8d57011497242c7808a0b1a03ec04500f903f602280fc894f011425346a5808a50b2192c04506491a7e02294608d2f011491c4695808a4c7a343c04525ad18d602286348d070114358467d83ee3ab2324cb2d15720cf459444d3882a10fa155c2d7055511c62699438804b009401584711151191e32e91a082df0ee40b7462b8d7a189635d8a848c3f4e2428185e08c3b1ad4b3588ab10a222b4431863b271230b412695c92b7200e410f84bb0c390cf635a966b115621443798657067a30b22f0c6cd0bc1187609e89688bc3195c2f045d18b8e1c2a2e7c7d3143d123e2c4848e8ad30f1c2b445cd8b0e44822b5c6610e510496330812489ff14ac27f44258d7e10921b4c6a106d110262d8933886ab15e483290b50cfa117434396170ac10d0635f86d8865f1a8c20441638c921fb2006c225001901162e680450682051c0b1832e8683058c0228355084e18ac30e8697068215ac38f96d702f2125c2e886828ad732340b1874c8683432c63f861f0d4a191c0b18c790b3e2c92197c3410a99058e022856b0d4a191c30f832f06aa432c0b18bcd08fa2c3a0b1c6a50c8e0114b6b832f02c6187a197c04506aa109c19785b5191915ae2d98c8c8137026c3a940458ad6173c1a0804524164e7460940458b9e18942b580450682482c2a6939d02863072312c3410b9e) (ReplayFast.packedGroup 6 0x3b5409a80ad1bca419c78d836706c6531c348876d02ea1d8478a87d523d502b609f807f03ca00940c9903f266e3c3469c80db19a602b43b68c08815b009403f81932dfe49c476a81350f0a4af2012c07f03ca34e409f8ef1004a05940c58de51e3e03b403881171dce0e6c0a8879d0f3e1e143bd8c251daa01c493b80ad00920a94ade8e9f062a51da0b2c07f03ca34e409f81c3266e036c10a41179bca01c4076817d19a63c6c05f855302a61e7c3bd8164804b04fc03f80250316070cb588f20804b029401f807f004a071418483bb04aa0f04311863304ae099408b82ef005a532420d817d1fd23c6c24b820284cb188c09f803f00fe4cdc0be8fe9092a3c6c7ea8278804b3bc46f2813f00fe0e6c7738025266e05f410acf0d1922334a012cef1007e01fc08e8f1f28ba009459a8b5b0b1256d45a14025804a2d042c195b5169d00962c2858707de2ccc528802512cd071603f89c315da047478f945d15d2161c57c4175817e44bca63407f80fe05d409b8f1482eb01fc0ba81bd1e3607146f28f1f0aa616c4786807f00a204a410a8d990b22099427e853d0a363c0c21a858a84cb071478d8de51e3e154c03f8129042a3664090821781f215b44e641c580fe08546cc81c5042e389409b8f150a3616c42db4217826601fa0e2c2151b3201fca3981758266389203fcf1b042a36642c881c51e2a050c1328e2504ea37942de807f1a7203041d687a10f4644243c1817503323bc410b8bcb015651c405382a519a6001c74f817b06b63b9ca028ed4842f08546cc82751bca05d40cc8ef104ca38940ae81c51e2a3c7c2c88f1b0b7a01fc69c83ad0f42212488480c109fa04740558acf0b1d05d610a8d99038a3c5413a8de51e3e099471285911e3616f403f8d39075a1e844249109101a03d40a19247263613f429e8f0328e2308c2c58cd31df6153c0bd848b13ba518c38e407f81ea065c24e821700fe517ca0b905902ea130c29e95fd13b909d61328e25042a366478d8591029615fc78f85530ee634e4402819d1de256d405c8275035e1e843cc884902aa2a742c642759c4a031c66982151b320674778814b188a56d4261849d0946129487582751dce0e6c5754805838a3c5410a8d99028615fc2c882651c4a3c7c3b98d39248a3c6c2a9814b2b6a130c0db89de8ee70304970457f8b7a09960de81c51e2a16c410a8d9904ca146c2bf8de50b6f236c255457f838a3c542d88f0d1e3e08546cc82650a363c0c228853d09fa050c78d94bb086b212c4af87ff297a10d2132c1c51e2a3c7c2d88f0d042a366478d803f28e637942a980ed04ca4e3c01384e9139909960c88d39127201c4ba780a6838b071429582151b3200fc9318f20838b3b540e294cd1bca07ac083831b02f23b9a0f5c52b0b75071629585bb1daa07ac6698f210f0e1ec410a8d99027e036c0e28773203e473c10d82351d3e39f401c831d2822499477d825b091653720e2ced503d6334c10a8d990b221e2c41c8f21108e1e1c3d887810f3214ac026853b09fa51cc6f280ed0b6e036c10a8d99027e3c6c2c8901f239e3c7c11a8e9f0aa615f473e8475038a292469c41eb8b221e2c41c87830f46211c3c387b10ede1dcc0f5804d017e14ec69c84a11e3e140c78141eb9e423c6c04582151b3216440d78e25027e038c80f8805239e3c7c11a8de51d3e154c73e857d27e615fc18e941508fa09940f54805827e038c80f91cf046a3a7c73e831d24ca05e417647738a5616da21ad4910869129606380c119a64a2469c4435886a3bea18cc1330631085610a8f1b025612946f280f102021e2c423891d1e1a164478f92b70afa143423a84771e06130684f8efa894b3c6c48e8f0d094a34e409580eb12d1129648e8f0d0b2205dc6698859025603ac2528f0308a23c6c23d84c12bc20402252c18d123a05dc4028efb094a3c7c5508fff213e26343b9922e9543201477d891d0926523a402c91d1e1a16440bb8cd3100a3c6a4b4c943128f4afca63494382ee334a48ecf1f0b62351478a42159c4a3c7c10a85bc863f51941764215826234e418f8591042a06c218fc50d123906de0db8f2082633c6c060950880673c6c78a85a102760c7c69c80c12a1604c40038f0d00663c7a18fc1971e3e078e6a28d9882633c5478d815d026205ec773815b0b4206ac6938315063e39f42dd82870e3a0e22098cf1b1e2a168409d8cd3018e06bc3d0910903c604c4a388d3882631e9441981971b3204c448ec4a11e05078e78a813b1e36168406381af0f4643fc7868459298e439469c819703c5243e06780c11e1a491469c48cf9e3e165c78d422f847633120edc59707590716944825b038a076a0dbc475047208ec76a8139046a39f41178e9f038a233ca6081db0f06096c3d1928919a6031c43d81b6919f08e411d8ed5046a39f4449c7b10f0e530243dc5971e3d0ee61dc87298a0e43921dcc59d0b363cca188c31b24b10aee394862707b2224c1dc91c3213a0aec1ec824b10f608c407282f082c30c440b0918a912702841ec824b2529170653e837591264bcc54085c109b229fc1ba8a8f0b12233c546915b1515224e53d85c109b229fc1ba88cf037a1d148c045c1919e2a340de85c1151e243c5458a890c7600042dc84b506ea29fcaf88893147629dc380937f150d1c0632d87012ca10dd69798a81099e)) (q (ReplayFast.packedGroup 6 0xf34080407f98a23562019c6ab05e100963c682c080273c7c0098f150066389401281e280273c6c0198e25028e004c03f9337021a00cc712801300fe042c78680331c4a0434009807f200e11ec0198e2501aa108a086ced5021a3b9c0198e25028e00946cc801300fe0c6c40e9259221e1e1c19d8b9d1d3e1dbc0878f0d022e334c06d95fa822f022c1ac94c705da0cfc69c410f80663894009807f266d04360198e25004a366476a812f006638940a3801300fe05f499b947b19a6045c78689471a71042e66980db200d02b628280aa8067004c03f88cf139d004e0858e25015a004c0198de48027004c69c81311e1a042c712810f19a6031c0568f15021a366409680f109423c0cb899424826302b478a8459021638942d2810f19a6031c0868d990e523c7a087c10f02621e5c41c80ad1e2a042c712810d1b3204b409c8de5108a3c340f28efb1e36115c2d0853a827302b409c4131821a22246cc410f821a366405681751e2902b6056810b119e3892056c10d1b32004c69c80ad021e3c3492281490262128444481b71e0504c60868d9901d63b540858e250f1e1e343c187a1280a3b9c09880c719a605eca1f8de4826304346cc810b2a0e3892087c10d1b3203ac08584031c49043678f810b1c4a043408781311e2a166c0d84131821638940568143121d043e086810b2d3e3892086c7a3002634e40cb8de502165cd47124013821638940878de5002606646cc81311e3d004e0858e25021e37940aa81571b323c7c08687a3031a1e0c3d0910902863bc40c496ed0216389406080ad2a0650ec7868e9f01be004a0c6c17b1e36334c2cb825e82af042c712812d018206b43d0878d0212055405680eb2dca500c18a833b229a2e720aac10f1bca04e60858154821f042c7128133037d04360858e2501825a7a085cf1f015a043478a8147021634e401e80d500d1042e0128d99015a042c2868f03008643ba085c0ad21de042c0128d991bca010c781810f0f262222087c77b102251c4a828c2319a63c340f28efa8217063469c810f1e1a24e40c78ef1021a3c540a380251b3202b409580eb12f23c0c0218cc52952334ca3887790f0a1e441a1810b1daa0ceca4e967e821f063c778818d1a72043478a8147004a366405680e3198a004c0348f031d3e0b2428682a50696239c3e888de821b00946cc8507021a379407888d102721e3a086c10d1daa05140c78ef1031a34e40128d990a0e14ac05688c31e1a038c03480130d7e3a7c16482a511cd04360c78ef1004a26f2056c0ad004a0432056c0ad1bca043c0aac0331c49054e18a975c821f043c03f815325a23662086cd99015a37940e28379031e05e45ce83111dcd02b6056810d1b32054e033807f00e50436056810f00fe4b42056c0ad08ea071410d807f1e2a04f40868d99004a38940aa8cd31e36095c0a985a10f4a252c77d81e51e1a11642754155804a38940ab890482a700947128f1b04ae2542086c1c51e2a03c409e81390f1e05d408641398f065332056c10f038a02b4712813902a6334c78f815509423c342ce87df1e350556712806f092234e20a9c1c5015a389409c807f1e3e054c6cc8f1b0b2e1dcc69c9289033a02e48758ef128b614520a9cf1f015a38940a5810f043604240d084a11e1a167446084c0815b071401281171b32054c69c81951de20d0c3c787830f3602b4669817d184a3b9a056c117029602b478d4153838a01c40a98cd31e3e00946cc8f1b0aa617520a9c0251b3204bc0be8f1b1dce0c6c2fe85531e3d043e78181db1bca043c71281c5004a36640788215047a334c78d878f0f363c7c2a98153032a3bc40be815507363b9a11ec1c51e06043c71281db1bca00946cc812f1e3e3c6c03792a0842b00946cc812f021a06de2868f1e821f076c0e281391bca043c032807f1e3606dc69c821509963c320dbc23d19a6076c0e281391bca3c7c2cb81b727b908f6087807f1e3609d413c8d39047a4a2213cc1c50272076c6f28f030182085478681e51df6113c13c4215842a442ca824279838a04e401d821b217909d60ed95b4847b539c10141db838a0de4781823d1b3204bc0ed8d9902ee06340c78cd31a722e7478f850d22a108f60cb80251c4a043c033807f1e3600cc0af820328ea08f438b410f9e06071410d84751e36043c0128e25027209d46f281971a723c7c060859728f2099466984ab09163bea13ac0251c4a071409c8f1b08ea086c12b887b004a38949ee81af19a61e9c40982651df60794a278f0c84cb00ec227937c84af052c0128e251e3601fc06780c71e1a334c78f84850b2e154c2b78b42821f3c6c78181c51b3204bc0878e2503b637940788bb71e3d076e6cc8f1f1c4a07140978f1b0b2e14340ed8d3903363bc4ba6832c83b73c6c33d81da821f07146cc812f1e060de412b8d3904ca37940c78b9d1e3e143408787930ef651c44a1426584ae3c6c78181539a7201c40e28d99025e054a12bc1c51b3204bc78d84751e060de40ca818d1e3e2e746f2850d01e2043c3c787970f361ff4a5d8f0d015a334c0f289a6815b379403780ac842b237478d41e580fe4f2a0e2ced504763c820bac5071e3d059605f873482a74a8478f4117804a03ac6cc40ad9bca3c7c2a98152804b04fc03f8c4503ca34a469c8025032640fcb7f9337017a036c9388f0d19a6) (q (ReplayFast.packedGroup 6 0x3c420bec099238a1d0436f81b70cd2193437e84630c6a53ec01381cd0bea17e455c94f90c06569c97e8123055a05ec0be81a10942107455f42ad8c9a118c1f0828f892e12d4213828e836f19a404c864d0dfa118c31a94fb23a20a2c04c912d0e8252141f486692bee1b8432686fd08c618d411f94fb29f2136433c90a3002a2acc5b78adf15ba4dc435b81b70cbe290a147cac5158e28f4bb28ac0851753ec55c42798bc2554c2b341a3871e14bc79d89211f59040e38180998132003c5954099801e068ca7d8af3158a2dc417d828b14b60fac5af86bb0c8202641e48a291ffe2d240818b3b0dba133c5ca85770af22d549438b188207040c499913e8207068c0078af329f62b141458a5b16e22d9c13c912d16de2cec35a82fb0df2040cb2d84cf029623545a44279a9f6003c14581a315e62dc43a68a5b16ce197c56283eb05f60a3c59d86e10a7a136485295ed021210e413c428f96de1ad47ff8b4914b62d9c56282fb0df2133c081428ba5d2101caf880b9259e1d3414585af0e7102c623180b085174bacaf4424d8d721adc0048aa681ff028448040b5807a010c089962b13fd02c6328863480bb1b74156400f801e068c02e82db05f602c44b08b59164a2d5c1f484070c761ad452a809900120e22058c2db037a02c401f803d2c3a24fc4a789490226383431d84b50e022392058c1bd05b6003c37c94fb0d9a02c45ba8b2f1ffe00040048375169a16e4aee838f13ce12d458e863d08ba02d436f92cf2bd20fa452f96850cb609143f8861922e631342a98c4a816b53ec5978fff16ea1fac5b595f10e02297a058c1bd0d9a0b6c02e800f0cd21bf431d828b049a006c2a085af000257c4a429623051e293c47e85c1065603fc0ce80b5016241fc03485191132086c8bb91c710ba17ec6de8e691f3a23047c1424d851618eca7d81bd05b6003c0d185b92bba12d418282ef06220f7c2e088fd14ba293c5268a591ffe0b14126431187ce002431d831b16590c16a7d84072bd257c486a92eb06090bbe31d82ef06360024188837511fa293218dca4f0e022ca2188c63b1ffe00241ba838f078e23f41be82c51e450c1642e864885df297447f8304851718ec0de800f05b61b7caf482ef0516297447e83059516002459642efa43a006caee428b85b61b4436f95e90c7653ec0de800f03460bbc00d85b90516293c5288a4d1ffe002452982c514760e3c4d584cf18961aa2145c4c7096a1b4436f95e9259e18eca7d86690cb623f42e08009161e235c1e1840b2b2e238418285f52bea0254593828b0ce2025c441832f21310c1646b83c30cb612d436886b50c761e24338828b1106220404588511fb220649c386ed10d62c8c1bc814b06610bbe36f95e9034653ecb118933210258645278b23161e4d440e788fd11ae078c1e18ad285b7017400794fb159218ec16d95f1290a0bbc51e42dba9f62b1c31d8abf0df219a400d8abb0d9e06f42dc95dd096a2adc16d8407259e0bc60f98ac285b753ec31d8a3d05b62b0c96782ef87d248c453b82ed80122ae216dcac7049a15e42148ab8850753ec55f81bd0d99017600794fb0b2225843a68407238a3fe48968283159228f4563805d15850a0e2c8874d225a006c8e28961080e53ec1418a5f16ea2cfc5b581f70a5e3adcb298fae850716443a6912d00363fe43508693238a258420383e9001e068ca7d82830aee15ec38d83ab16462c4c0ca89b509e10a0e31d91c505062bf45948c4100122a1a141c283167a49ac528428385f6006c8e2833d0bf60a0c36185071f5d0b064f1827585d6004a007c1a329f6003c2c8874d238a44b457b8aad15ea09d4578833d15d109d60d18af70aee09d47ff8aea855b15dc49342798db607dc2f242758c5e567457f400f801e068c0048ae683eb068c57b400f83462bdc0d181f515e247143a694fb03462ab42e08af50d7a5a14455800f222e08f49438aeb2aae2b920fac1a329f619a413a90b32be21d345568af514f21ad432b837d03ea467c29e8a4684eb53ec556801b0cae2bd453c81f58c76543c44e88630ce212d48d88aec83e707cc4378883017207d4ae4823f2de507d62e3865703e621b443783911106116c826405d8cb6006c31d86b504ea30b4b35837b271200e414e81f511560b6c29b805d10a245c4adc42758d421a4c2bb8fdd09ea2b320d4c2fb07d6091432d965b2ca207dc0a5932710e604243ac82ad0351068e13a83ff04f225841ff92cf0cd253ec8bb95dd0d1205740d1427987fe17cca2d4275a71a19a4afb827504f206f459291dd25d509e61ff838684eb0ffc2c8896084af29fc55d837d167908f6aed85c2842b390c0bb8cde83cb260434141e38b8617041c48a7903c629fcb178a8d2d76161454685770b8242320f1c1e3071217042e141e3951a4a2c2c18a850d7643ec53d865101424b4c25a86250b0615dc0f281e310aa16b40d585310a56096c87d8a7b09ce028427d41e58aee169c42a81e38eaa474c54241db987644c20e2c7f3117618420dfc585108222ec4d18560836f1fcc3f881b190e221448d041ad878618520c6d4f9086105d63608083000247f203ec07d1161055e1ee8d8e82ab13642924139a776420491b8bff060a46a2098c6e70a3a481a04cd1430e11022604c8088825f1174247411781ea47b2087c693099104368b280128217) (ReplayFast.packedGroup 6 0x12bc771838f06da4adc6d040638132521400294fb00c21c4c8aa928905150186246838f06da38b479e859d1e69001604c8061000a44b4af886e100c6029436084d90002279428f40a5949e0b5c50e4063814a026400295f105d644b43a080610cd21bf40739289021e02bc03194eb299209bc2554063a512112c1c0915500c62802057c001015d018eaef91eb00c5043e94481bb14024c1c8aa40e7814a0264002912d0e8202d4af882eb0dc25214030810f0d5e039c0009707015d039e07381bb0326148c90590dc821f029404c80052be20baca4283e9225a1d0433495f72c460184a7d86fd0cf2039c0dc81bb032a064c412930722aa12ac159848d291e098c12c826d1e0d039e05791eb002a4022052c099000a44b43a095f105d619a4afb9623290a53ec37e869d164a1b0426c867902721d045ab8b2509b21b8439080010012148c28f838f131206640d484392af209e45d240058cd2001407393b122aa026405292cf080e0bac8e2874100360184a7d8721091a043c0c781710de20a3c0be8f070b263c220bec5990b3e3c5a0b8c38f05d61a744c48890821f0264a7d9155091a0e3c20382eb0e42074420e869d13123b447658ecd1c2606a422c83b91b19039e0028099014a4b3c20382eb238a1d0400d806129f64a240ca819d0336107434e818507c60e3c4c48ed11d963b346c689e11bad001604c80a5238a1d0403084cb01b2026403080a5238a1d0426596b1000902be27f8f0f1e22165c70e4005813253ec03080a5238a1d04265957b01be038c05e806523e64b3c20382eb0dbe006c33486fd0bea57d49a8873f0422126c2f88027039e1c4c241812315a6039c057869d13123c647118ecd1d8e330418389fb000902be17595db055213fc13140a580c20264a7d8669014a101c288810f219e02ba087c0b90e71029600d8061013201ec33495db11a605f405281b7095e08fc20e819527ee043c0b8423f836e19a403080990036234c0be80a5164a0024087823f27ed06de33480610132006c469817d014a150c175807b29f61bf48f98283164a1a7436080090ee20e3c4c48ed11d9a3b1c6c68457036d0a0e04c801b11a6576c03082a905d6006c14185fb1e250a0e03080990036234c1758282851f0e3c7878f111d9a208c2ba8583162105f604c801b11a6576c03094fb0cd21bf439086210c6611bc246817d04de126c24e828f071e0bac34e89891da23b346958cc11d92140c4ae428f85d60a3c154c3a10b9e0ddc47c852f2d910a3e1318283a60e13fa136c593199e34d4a008ef684c70e3c7878ecd1a62332c411857528f105f604c848d003605f411f895b0839096625c84de847f0264a7d838f0036234c2a182eb00f61c8434e89891da23b2c7668459035236340dbc50707a22e8c534965b160d06a60ce819904c505f604c801b11a6576c030807b27ee1a840be92eb164905f600d909102e32c3c25c863d06360bac00d89e302e229c45358473250105c64f184b90c7a196c33b888120f62c8c8ba8b20814b3fbc2e840639e1605f478e40618132193403086930e3e1c5c39986e10dbe006c03180a508c653ec52780b92ab205c4014817b17b90296349846309ba556432a406380f602640db80610dbe029403183eb0a8628642808af0814b1a4c399911080c753ec03d80990cd206dc03082970c9a1bf423186350dbe5384370801b0d265b0c031854315da06a45a94063852e0bac0318eed1dd2164c7754063852e173c16b852f0cfa289a030c0992bd2195412c863f013257a417593f707d219a4844807b036e1b4432686fd08c618d4a7d865b05ae576cad58063011601841be86b926dd018653e8a7929f20f0c0304063871e0b5c32d863f047e11d425884b50cee220443f87cb05560294a3c8063177e333c5dd8ccd104615441c84259813257a43349089036e01ec5018a19143a53e41e18b7f0fe25a14ad58a08836f28ac04c81b72bd2278c9fb83e90cd2422431f8af514ba09b43f9935704b106de0db86df16d10966ad58a8a836f28ac04c95ab1516150caed807b16962bd41e28259080e06da12cd5ab1516521459e84cf06822d820dbca5d13c60aa20b8c0990c9a118caf880b902e23fbc24b407b80f6096404c95e90dbe1b24349840729f619a4aed854323ca06dc55a8aaf14161bdc14141b784b202640db807b2be257a436f86c9080e53ec3348ac70df2576c1418a111426285c29788ed099e283c17b95ab140d0a0e31f82f0836f01ec12c80990a2257a436f86c9080e53ec334854315622d5c5928ad70df25a8c0f9863f1429068e297858322ea15d441f883b1056214cb65850e80f753ec562809929f6068c3a08abf0132068c3a0807b29f619a45638a3d156e160432d863d2bb62af437b845d11da2aecafb8aad048a0b2c56041a3836e53ec896801b05062b1c55d95db034506de12c94fb05d905f62ce899680f706dc12c801b02fa01ec04c94fb2b3a234c592828f05d60ab2162c15d1fd10a3e07f91e507ca02847f786932c564fdc0ca828b8336061212cd4fb158905f60be8099275a19349a994f91ffe01ec0db94fb2cea5a8c5568abb15862af45068a771582133c1a0417dab56026203dc6690132193437e84630c6a53ec967961d07fe05f414596a304b2008403d828f2a850ab65278abb08662af4506858305ae))))) (q (q (q (ReplayFast.packedGroup 6 0x37a46d28ea500e200ca00fc01d0032060400f891500f60074b5180190302007c09685dd07d202d44a488ef11b2487c4a2401f8d82007c1ee8d8f031a490a00ec01d015a249408980570996040ca7c401d803a039c05a401d918e02b400e8937003200f401f81a10226010c05a80570bba132c14a872100b61d2c30089310b0a3eda056c0ad129d010e02180410cca537a056c019016a1c843a3803d00fe016c02c80ad072e010c020803f118e252447781710d961ad409c890309c20df46f48da51d4a3cc4038834b01e24a0c0a889132eb21e7209cc8ef00b601641cb8041007e177415883e907ee23944478914815b02d40568165027205ec463894902e2100436586b511ca583445b87552cd625120bdc0b50e4202b43a3830102f61ba40be974909b225ba0bdc0b50e421d1c4d7899b00b2152c0bd898282fb0c5402c803f0a96153427e80930d2d05ee2e680b48273059405a8721015a1d1c1808059228e1b24374854b1ed604e40dc4165815a0c041f4894f228e1b243748139803202d408984b5007a00fc49b88c7129224ac0b8819f0d6a14bc2c381ab238216a2073c0e7120502b6056812d816a240c48a80e782da2522056c0430032461c01e94c880670eccb12401d822656ac4ff4019924a00cc056893701ce253c05a814b003a00f402d807b2d4623bc46c81e91ffe24c42ba8585123e53e41e183dd02f624ec48a81d91fe232e400c8d2281cf15dc2bd8931124a4bb448f40ad8066044c056894f01ce3ffc49240e7926215e409640ad829602d40898043007e02b4290892b128a039c498848f08ba04b6261891e815b16bc0be40338226016402b8043007e00cc0d580ad025a063c20481c30a4216d40db88c8825b010c01e803f042a3db46d68f651a8601b405f80eb0256143494780a6815b00cc0bb80b5008200f401f88c7037a057c49b89310b0a3ae46dd8d5319ea01b40b24033918e057448a815f0296553c1f480b5006604b405681cf126102b62c8812d016a1c843a280ac825b436c45f80b50226010c01f812d034616bc29081d1027225ec9df897e83a3264c9df898e834705f42dd412da1b622fc05a812d130e420c4c581a32dd6263a0d1c0410b0e42044b9412da1b622fc0208ba1025a16144ba908121062662096d0db117e1fd442185628067553c1f480b50226015c020803d007e016c49881a3039e1bec0e881f51d7236ec6a98e67025a1b1c78b84cb00660bca0fac0b50b0a24da0e8c0b50dae05b417d83a70c2e1fdc2c28b56839f0fa40e881cf02da26ba0e8c9370e5a161441e41cf87d2266c48891830b0a100423388ea834716440d180ad816a00f401f807f1cd636fc060812d035e1e8488480ad05a105f60c0817d13e21c5a0d1c0b50226010c01f85af0a4224ac09cc6d5110902d64aa8139022600f401f80b50b6a068c70688c681cf039c46341a38272068c08980b5007e16d4b0e803d118e19a4aff81d08347068c05a41bb879623620d1c139022600f401f85b50f9e231a09cc1bb12aa016c0e781a3027258740218041007e239449f8945120607dc89686011256006c75887db1d7d068e1fe81a2839f073c0fa83c304220f9c1ce961d008200f44a7893f128a245448188ef0cae23fc472866b2d020b545eb894883eb07d4108c945001224920fac39d03ea587c0e78a0500b601641c6803f0422242c484801b0d890846020803f1b523aa41a28f2683eb587401e803f037a4ba40e8c1a10296245449f88e52cb6240a0e7d4e700ae016c17994e70086010401e945b29920e74002808d071645ea0bec05902f906ee05a89548373266c4c1852f135d06de021803f0a8d06a635e8925001223ba09cc6e307f204e20d1c86114961ac20cdc1bd0b7905f6b33854882e324dc2bb857b1262247c861892482730c248a3410f89b25d22081c3dd1229039e01e803f037a25aa03dd6a3003a007c1f1818d05c24a4a03cc6c12d59018e97584f3213e147a030c3b5246d0116175971100250016022800529f6026403095ab06d9018605780450132193403093531ffe19a4a7d800500c62dbc231807b2b560e3c03c8af316aa2d244bb8b3b0df2039a03cd5f100f219e2073c52f0b06133c4898c4d135102be2a1809880c7026402294f900c300145954045820601140fa8045000a150c5794045808a00142ed40458df20e64022800500f61bf404c8061290a57c41f48b191692296c5958a910f2a1174360867909b21f3409c8b6680c302640028061017214445aa8b4916322cec0d18b6e80c30264022800516322d2437c800500f6117452d8b3b15221e5417583eb0f9a2d9c8e2874116aa15d42c18f16808b001404c8045225a4ba459d888b16563ffc47c806111421a72030c5750b063eca022c09905aa00143a08061008a2caa030c40701720afcb5b9644808b011404c8fff0e8200145b794fb0cd2222c34e88f90aea2cec8ba85830a5e20fc41d882b10a6143c2d585a7087206ac25a84a90c420182022c0990d823ffc3a080b5000a53ec33486fd2be257dc26c867911161a7447c81390aea011420284ab0966132c771957b2bbe0db479f4045800a0264af8888b0e821a747ff88f90aea1bf433495f709b21b84a7d8063260e126c1c086c103121c4c1f1804480c7026433c8669290a13f43a080b5000a53ec03181950326) (ReplayFast.packedGroup 6 0x113ca134129808e4af208dd2bd17e5016608793d526c208d401581c900b20a442184117843e30bc0878c62809f17242e280231236316462b85b10a364772023c0470266301a023c04f008e046c024c18b022d011e0948bf302562f9c09b8c5d01da013c02480471766172c2e481d7065604c40c88bd500e21d443bb927683af0e3c027c04f026e3172027c04f023704ac5f3404f8676012402785cb0b8e046c0c5819303222fcc6298bd500e2078461381fd0efa50ea08dc33b008e013c2e585c90b8e046c5ea81d701d203d45f98071026a1d4462387b906b607f461341d78676014402785cb0b92171c9c7931b09fa315c21f88150f7e07f40f3411b80a2013c2e485c701aa046c9c7931b09fa315c21f88150f7e075c0f3cc2703c30d6c094c135188d046e028804f0252172c2e485c70052046c8838297026a311c1ad835f184e07ec3e08817087a315c117860883af172c2e381fb03fa0a5c19d80bb00421daa0e9c9cf139a15dc4ec407f8cce083c7de81a305a61124059807e8373033ca8641b783b215120d5c65d1f924332022c7490089069e22f84610e9d004600893fa832b54ac10490d1059901e60c08078830b109c7e9404380860f7484782c507fe5c2a021c3dd2ba2423c02181950242296ca7c8ac516322d2404a86d708ba2a445af81851451010e021819587d20b12021d08f2ba24c5c09080430e421b046c786a30c2a3f0c30d8095066e53e4360818109e2109c84f93ab0512418c45d912710c622cc44d41858b8a3f2a090cb2b012a0484593417d85d602940094121824204f6598800513910486591813d0241058623188a8827b164432c8721165a1d2c33988bb10c64d64b028b0e824318e45918b2d0d961adc090889b1106213c2ec813d14fa076450e413d87ae0c0c84c4121965a1b2c31c8923143a0b7416b82df0832048453e83d7060640cc5de964882431adc365865903b248d44d2866f0a8a217c09e84591f8a592c81e411583b226942a2866f027a0e0cb4940fd8b0a273a06cc095000902c6b1380fd0305028e2ba8b24813b15dc0514097899e162404340958c9e1234b518095016257ac4e4409581620aec0b096a307ca193c0be8195013a025cad88e7507b61a4c34d815d0822036414683d324a20254863802d086e061206cc121016205f41f295b10d3610441ed815d032a02748cb82bb1cea0fa435986990d265a8c0dc81ab29ce025c06c816103aa10dc08a81a70b5e12aa0d3c51f084a18f4af986592d52151443f8fc5277e420c5d7411586721a6c3498115281a00b49e38067030b09cc0c241158056078408a4121816205f41f295b10d3610441ed815d0d2639d40ca8097013a092c0b0812120ee0ce4a4981a6824349440e99057012a431c2fb8373217204820cac17d0162092c1f2864f0df6208414992510462007c070818882fb03640dc8659016206ac73a83e92d460f94afe817d0e4e418445c88511176218c89382bb084a18f4915955f02c200f4ad886b30d360f6c1258195013a05dc0e9907703aa1764aeb8b60832b06e432c8e7507d257f439390611176218c31e83e52d3a595437d882105aa19dc25a922f08f105f60588161245600f433683e52b621a6c1ed8e752bfa5a74125864f0df65524253849b032a2084172817d02ca15042dc4195813a05dc0e985b903ce1504662418582420dca08ac01f089a04542a089b0816302c40db80d9ad462cc2058d6a315ce0f94ad886992d465bdcb5186fb01b22c3c35580b081b306e4b518b270c722cb437c81d7164a12e422e88ed1642061406c87d8830b57c44e440d98cb6091416540b1ad460f9432786fb01425354349866925a603fc9fb80b1098a4edca6480d9286e06540c241d78e82539a0dbc1b72d462cb20dbc1b703725a8c5918211042a1c845738923038629f40eb93bf2c960fbc59089c901ce19520ebc6b70c721b2c45d88b9224e218c428844729fa1764b54889b2d164634267845703ae23da10ac6b7037218e432c96a307ca19cc2c288bb12c6449c43184270bb24d640ea8555161d0846b518b26841717044dd41ff83962dba01fc03f03a107de89189da83eb126c31a41e986020cac531835f0665074637484b6839f19841f7867315e9070e55c8ae70bd62cb20ddc425163d06e6b518b2a836f18348f241ab87ca11a20d4c13f266d036606c868083470474ad940b5816a0aea0d0c3f721d5067e122856880330064235416f803205ba0c7c0191281063600c89f682e700640b9417d80320b9a0bdc019050905c600c82e882cb00640ff4151803227e209cc019181504b600c8c6e82270064105410f80322642081c0190fd9039e00c8370816b00641b040ad8032437203fc019219101ee00c90c080d30064124405b803213a202cc0192951015e00c905c80870064829404180324a3201fc019208900f600c8f868067006477a402d803200b200fc01900d1007631c8c108033249400f801d003202d40198399129e251431d8659035200244778a0509c200f4481892b0dd214f4087403d8daa46dc1f493a3118d00ce00f80b50e42016402b8041007a016c3a2894f1292251435a863b0d961964004839711de00cc17981bb002646dc5f883e9059100ce05a8659122a006408984b523163f3418483e912064efc1be88bb2ad600f403f8041007e)) (q (ReplayFast.packedGroup 6 0x1960328c61010b165c62f406580ca315c0068c2f019a014c62e8047035e1e844068143000617242e3950b01d2048c27e844280cb003461780cd00a631740a180032772146c07481050a95014e0068c2f0006011c0428c0700ca014c06b8141188e0374245809b213e315a04dc227019a00ec229809b217613f43c39733024d03760428188813717242e384530135035e001801f20ce037c0bf405398c60214603800d185e000c5d9805301ae309c06e8c5701ca089c1118c47183e05040e38bdb0bda107c51f40e58076033402390bc81bb106c24f930501c9035e10f80d680a700346178085180e033400180471766014c2298c570836127c9828c610b36039461380dd01790396a5381cd03e902f62e585c701c901960068c2f010a301c06680470b96171c0328067043602f463191cf184e31842cd81b50f421edc072c1fb053a0a7c629819d17a9035e06680470b96171c06b8bd5033a3184629859b053a07ec06ec7bd0369035e01c85cb0b8e0a7c0fd87b70ea502f60338065001a30bc00180bd023d02160068c2f000604fc80f80e3010a47b405ec0bd0252311a05ec0210b8e17146318235239e307c613831d0f560a5c14f80bb17a90216001804917e6086c09f800d185e172c2e381930322314c5ea80c30542503c3bc87bb005707ec61391cf18c50036006802b188e021404fcc1f2926318a042c2251126045a035c4a117a901062d08c5e805708dc0724011808e14ea006c0850022003427e8c0718b231742d28459019e4392006c085180e31640088c5d0b4a033c02385cb0b9200345ea8035005603a407a8bf300e20102015c00d17aa00d40428c0718b2004462e85a508b2033c0158c47008e2e6c0238bb30ec2318c1128221183e0adc613400d80d62f0c0018085180e31640088c5d0b4a1164067802b188e01dc5e08c53013e049c0068c570b72106c580816f0172290204fc003004e0ad461380390442027a035c003010a3164008808b00d62f5453a909502fd01ae6038c5d0b4a097a020c74f1851004662c8003008e172c2e4814318c608e448b804117aa037401a8bc300da01ac09180e9002101ae2e484fd0a36315c035877f29050216070813f003e08e4631402b80065cb2006cc5d18b21694067862d18c1000e023800318ba0034613802b02820d5c629811b18aa021410d821f18c630bc020805701c2035c06e8c59180e2f545e185a5054a44ca042c02b0282003461380390006317419d80470b9617242e381fd0f821efc40b8085046604b461780e518b211643af80bd198a10f462b40e581ca22d2096c02b010a08cc19d85cb0b8e003461381fd0f6e1e8401c800318ba011ca6b8c59203e22d460380df2dc62f0a042c33b0b96171c0068c2703fa1ee43d6811b18aa00ac0a0800318ba171460f81dd04b604b422c8c5918c6015c11d8c2f010a09845e1412d8676172c2e3800d184e07f401587bf023631540a08039008e1d7c05e81298272318a08dc00318ba115c015835718a60034613833b008e172c2e380591012202c3df878b03fa080410f8297054a30bc5ea80d72e52046a015c00d184e000c62e833b0b96171c623822103fa1ee4401802b18aa024622b80588057311c0068c2704420cec2e585c703fa1ee43d68117183e1814631878321fe011c9b093d504b600ac2188475014204045e180070121045e2e585c5063a077a062c457085900361ad8c470676181400687e518c65a841918c1e801b311c2e287830f5a003419c8c1e80b317242e2842c8007050c00180c5022e309c1ad8c4700b204a208bc0c5044208746238c1f1232318a062c003028603142a44107819e07ba062c33b0b96171c0628c2703fa1f0440b85c909fa146c2218c56818b0d6c62386050391016628b854880070cec5d985cb0b8e0164603800309de13b41a98c5f188e18140949301063a307c06281fd184e5a8463140c58f6e1e845dc8c6080070164603833b0b96171c2e28c55018a000c1ad8117184e041c0fe87b90f06200ca80891b01d24c6c62b400398aa000c0628059180e0cec2e585c70b8a311c094812d0d261a6c0e48c2706de07f43dc8783100650fc48d8bf318ae146c1ca41c986760ce44518c1e825b315400184f882532ecc1108225184e307c1b2836b03c9000e02c8c070286011c2e485c501f2145caa88c5f022e311c001821b00a6089c2168c2f100604b43d188dd18b1000e28b80f92aa2045c35086af0d3201646038143008e17242e28129085a200c405878b287e54045f98003032e1d740608bd482530cec2e58455089e31646318c5700ae10842508c2f0bde2f54613953f053e07e45f94117818a0164603833b0b9617242e385c506ae0d6c6298c27020e07f43dc87bb0f06200c3bc943f2a0210b45f98007009a065ca1d8bd4820f087c13e8c2e818b0cec02385cb0b92171c2e283150c0a0d6c61381070f021e1c3db880703fa014c21640598286011c5d980590c0a0c0449e945306b60d7c0f4947318b2309c343819117e600e408b8c5517aa03b422a80c50ec5016619d80471766172c2e28c63021e30bc094880b009e315427784ed00b20d4c60f89ef188e0c740ef87e9202504a66318bb30b8a1e2c3da812917e651cc28b81c918aa13bc02c8353183e003462341c981ea062c98d8c5728e613f42e485c7009e) (q (ReplayFast.packedGroup 6 0x1246f5813f023e06440c98f491a8201c402080130542030c05487790f0a3d840c782351e4e508c7424041821e3d82010c047009237ac01c851b1e9a13f47af8f5508a200840c88d4115f62134a5d8f5c804300e428d8f4d1eaa114402380490076147427e813f18ce1dac09880f70656012c13d801301a201047a58c23102e255c7938021026a0152025cf5f1eaa3d24b0383bb11d216547ae40479eba00e408e8f5f139e16542048f5480831a1c2a64039a8e6061c06d92fd015900867938221044e08947548ee71ec20084742402580ee034c01c80bb09423d347af80250322515c6d4402581a6132c2c8807700724a2404a80bb013200d47af84a11e9a004c71f80cd030604cc0cb943702ba06bc6d48f490bd21e84286833b004900e601a801301a612847a680b91ebe00e42658437086200a47ae80411c7e2a6c2dd80cd2aa254246d440418b2205dc2d88deb1eb6114c281941880733d7c0698f4b007238fc0bb8deb2b6a3d742a98b2309e616c42654039807200d40098077050e3a1411184a11e9a2fd400980cd0b2204cc1324039a512091c63386a4806b4a24633827105021a92015cf5d0b2e3d7a013c5971eb900864c0823118ce03840878f5b00423c9c0a2822f1e9a009c34a8da90a12054c1cb402786ba17b2010c379004200a40e3823102f607b2011c4591ec2043c7ad401f882a113c21540118dc24292006c4d900c5000e0018be701d6003462e802711a21e3c00196af17cd00360068c5700062f9c2e485c718c2143422188170f2e2222006c00d1786000c5f380eb002200dc2508bd5017e01b4011400d801a3154008848b0702007c62f801100062f9c2d88c0718c21434a848c57018201aa008cc590022301c62f85a300062f9c07584028023003462a8c5f00062f9c0088bf301e2316402381010f16211c00f8c610b2a14342be80dd18ad007e00192b717cd004601a801118ba317c0018be701d6051c62c80470b96171c4a3810117aa1e0406a8be50f6e007c14b821b005500d60bb8bc28023004462c402780062f9c2838c608023004463040238b9617248be40118006230c5f3400d801a31742e285c900220312006c0110b921714216802318b2009c603814701c6007c10d844f001a318c62b87b9031e51943d680d6804f000c5f380eb002217242e280270b22542c026842c804f000c5f38027188e052403940278022000c5f385c512360a8c95b8c5706760d1427e8c632056309a011c0110b921714011401190161e2c0018be7008e4b22006c00317ce171c22b8455089e317462c8c6318ae051c07191cf031e51946138c47061e307a001c003002201245f9800d18aa172c2e480ed007206445ea803500e21d3c40080268073000c008804917e603b40068c55008e171c92e84fd0072203c1898c570a36317497a8090807300440068c551006009e048804f18b900466308011010a301a008c01100722fcc0cb8bd5001a31540138c5d08ae301c023805910061e8c1d64039801a31540138c5d08ae301c02c92e3287d009e0a18003004e2f2c5f98c07024603a40148011001a3154023803918ae1dcc5ea819d0172314c0b58b010bd100e602385c50215009e0068c550b8e13f428d8c6118ae113c26987ff1096009c5f9858b0aa6317a013c00d18aa113c2e384d30ffe00446038047032e3b5c5ea4011980e000c0088c5d282e060a008c0110006003462a804708ae0164401880b10621e2c29d943f09fa42545f940118022010462e40118006003462a80470b8a1dac903851b01d2042c62b400d80a6316401c800d180e1674630400d80222fcc001804b001a30bc5d9813f24ba47b401480270042318c03280df188e05ec3d893d50f0e027a01cc003009600346178039027e49748f680bd0f62318c06fc021004e00a45d98065188e05ec113811727aa307a05ec04b000600e48f68021004e00a492e813f00222fcc5d9878718c60194623817b27aa027ea118c1e80cb13940b388e1064a1b948134039801a30bc0238c0700721e9c5f040398096014c62c80030b92204401c920709fa146ca418c568073014c62c8c5d08b21ec4008800300960034617803909fa4e146238227022e027a01ccc5d28322fca008c00300960034617805318b2034402380492322505c84a8c07188e317427e85a5044e11640088837106a1ecc4be90bb022e315c01c8c1f18c6309c0e394a680970034617805318b20344001804700ca012c02481970332301c5ea8c5307620a84ae0875a809731845f9805318b2019462e84590b32012c62b80bd03222f5437f80dd88ea427a05ecbf30096315c0298c5900ca31742cc800d0006301c2dc80bd033a0c645ea40bd8836314c0b8964516022902025c05318b2019462e859908b2011c2e494d30a06012a032c0bd00ca2fca05ec05318b2003461780030b9203d4ad68965032e4ee462984fd17aa315c15094830efe1d6a032c0ed00ca301c0068c2f00a631640688c6101371674a85406580a631640068c2f0006172c2e485c70092064c0c88bf318a62f5419482a1006a01c462b875b27721ddc074875080a7003461780031766014c62e8065180e407c024821b17e6026c0c9819118a62f5415080c300e202a43bc87af0f7602f4613822d0452035e6238117183d026e024876b026200a42778767030d) (ReplayFast.packedGroup 6 0x3403689c90022074c29e80090036275c4e889bb00ea276a008c9d9001a01b44e689c90022273c29e89cb0036275c8b489da802316444ec800d13ae1d3444f89db225a006a006c9d700ae01b44e68071114a012400689cf0e9a074c00889bb225a013c4e5401180122722006c9c9001200344e1805700e222940248ffb1156276435a806d139a1bdc4dd85c305f200444e584cf0d9e56543b289d32b6e1a32008c00d1386015c03888a5009222ac3f088ad10e2276431d89c90022299c08484390bc2274c96783e924620d3403289b6801b015c03888a500922724004807d001a01b44e689d9138e15e44dd8071115a21c445589cb0c62187c035407d939200244dd805700e222b489380b500fa26ca038c9d90d6a18ec03689cd1392555c9578707138e074c00485c3016a18a2024c9db0d96196402b874500da27344e48fc510524efcb2683e901fa48bc26c893313a6178c2f084390a3e148481786e9066a16ec53280492499015e03689c913ae015c4e7807113b601fc7e2964d2a6e48ba03fc9c9001226ec04a89b310be01f691a89d080ef1b2c35c863f012e5724adc96a90dd60b7c16e857080e322844e4405793ae02544d9863f13921b0403689cd00ae271c47689cb2356109c038805982ea276a02bc59113ae02544d989c9001226ec36086fb275a53e4326874b2cea0f0c4e189d12c7e27048ae8bc907d20de44f989b705aa1b8c335805909ea015c019407188ba15d425c847f037d01b67ff89c880d70b64b4289be80cb561c4df4063a75a19d202cc253146a0b1c1674057861658d201ec03d11510156592800916a9014e3a1800680a3099c047826a809f22ac42888af0b061b3c297891304250136175810c8097491c0bf404787ce4a2c003404182d20baa01fc6f90d4d00e637c8876806b173c59d401981ce0062015c40100fd00a636c807c804f06f45684025909e0c5a011c6f90e15008637a834e803f54ac01f4007803e008400386c4804300840118e3f004e164400394871b51008e0108f5d1ebe16c47aa8147000e36a40958037004a1e043c3878d0ede22242868f4d037a07040b2821b005205dc66e80cb06b242ec011831f1ec100a67ae8f5f1bd6154cada89cc804b001c1038da88043001c6d48f5f00423d540128e3f028e01ca012c0eb019e026a010c02109fa007a010cf5f000e36a40108f4d0a1a007a010d1dd1eba001c6d48e3f0b2e521c060802a803f001c95b8da88017200c00f4007804a008471f80071eb604ec014800b0eea3502005cf5f004238fc014802527b637ac003800b006a16fc5928fff01ea0b0c0cb8127248227b201ac007004216ec003802900422c9427993cb031100960038029004238fc06780c70182009c7aa8cdd1a822c94012848b09e5001e0108e3f00164b0c01380290082001c0d7402b89423502003c7a30f061e8488480290016008471f950b287e001c6f580a728be3502013c0cf006a3d52005c02b1e96002c7aa8f5f004238fc0138f5b0b3604ec06784fd180a11dc7ae400b804e3d6c0108e3f027613f47af859b00563d2c22b853b10661e940058f4d09420eb46a0402b9ebe008471f80271eb6166c27e802b08ea00e47aa848b031100e609d80cf180900ae005909f1e99002e0108e3f004e3d6c09d8f5f0b3613f4229853b105e20c440690ff184610ec7a5800b00563d5401c8e3f08ea122c3988cdc807313f40138f5b08a6008471f813b1ebe166c29d882f101a10ec2098c2308623d2a015c4fd004e3d6c22980211c7e04ec7af859b0a7620bc40684410bbe20d40dc821b0c023d82013c0211c7e04cc0108e3f1ebe009c7aa859d019e012c28d8f4d008e13f401589cf004238fc7af8197020e0edc6f5402b804238fc6a0892d0f4e0eb2013c143004238fc0208027019a00aa013c0211c7e3d7c013804709fa273c0a180391eb9012e025851b1e9a14740a184fd004238fc7af8c67009a0144228844f1eaa3d2c34384ef1eba03dc2cb80390ed60d44185805b0161012e0108e3f1ebe009c5928047808e00842de4047804216ec27e851b0a7a3d340108e3f026600d42c881af03121e844068c2318ca3d2a020c021026638fa01ac0cd018e03047738cdd1a82130c01a4039804238fc7af81af0f424424424858b0aa637ac0cc81971e92350405582a100573d8402b8ee6805300840158e3e804300847ad813700823d5422c8f5f0b3200a427e853b106243fc01c8deb02ee236c66e8d41298e3d72020c0410352011c6f58f5f1eba154c0108f5b0b2600a42b98041023a064c56a8f492c0e2e9c1f683f1161255d453640399eb63d7c7ae85930071011e020818b035101060148021027e3d740208deb031640c40bb8cdd008e130c587847d10ce3d2a023c4c300190106014814b0ae63d746c58f5e8073052c2b98553299a2c8c3c5800d108e011a014c0211eb63d7ca398deb00724e3c01480f9008216447ae856d299a154c3c58b23108e47fc023c4750af9010601c80211eb63d7c0208f550b32273a020c1a9007351cc6f580211eb63d7c0c88d4100e237ac0768f5d299a154c1534021804206f47ae8f5f007251cc6f58553042e4e3a01cc021037a3d7c01085910b623d5427e851b1e9a00e47ae81771bd615cc65f40399eba550466e402180720084020811908110106010901f008e)))) (q (q (ReplayFast.packedGroup 6 0x1d8a00dc0951441000e001801b16560604031401b8036016c0019213288a1bec04685bb02f2010438b861b0e6e1cf435086e325d61a7c59188cd00c90106001805b011a006c46980950df61a4c38a87370e76189c335804100d1006e02d8003003646e4041405b8006016c2de81bd001901967a28de90aa63d0202dc05b0156003202dc09500da1b04598806515e6019403686b3096a016c32c8aef14f206dc50c406580da1b0402d80650a9e01dc0e184c300cd01de03686c1165501b603680032222016c032854f02422b9c0e18067165501b6001911103024d8c27a40698e0a004a032c00d00ca06f400185bb03022c8a032c00322f1016e001921280970bac47c8012804b056c0598088803f039c5744003809602b400f80a90116000c09087d32c7a016c5bb8a2f16ca2d043678b4f099e1bdc547802511060c9cafe8a6080b7000c025812101521f4c056801f0b22016c59e8065254e2c42032c6cb024258f450f892914fe196459b86b90229016e00f86590006012c090963d01520e64056833b0daa016c5408b4b125e288435c806516262d14b9092350cde26942a2885f109e14d4299838309763f14441875f20c60c9c3fd83f280cb012c00192a70241016e054804b0006016c0a5801f0cb20484b1e80ad227622ec893812f00d2019458d8a2b269a06145b04069a54e29ea032c01f0152012c001805b029604bc32c913b1172133c36a86f502421b0401283dd29aa2c5a02dc1210d820c240ab40038096007c054808b00b6000c57c8af515d62b94573800d2d8a2ba48dd8aee8007022c054801f015a012c02d8067012a01a4389806d00062d2c58d8a2b16c2117412183af00ca2cf2001c0ad0416022c00f80ad012a01a4389806d0c6e02a4025805b00ce1b040018a210a52286c8dd8065143d000e12183c500fa000c58b8b4513a24d54b628b3680db2a3c517807d16c901a604a808b0152007c056804b00b6019c36081811f860f0c0348b77151e2c7c5a786b905f218f400681bd2d8a2d0436784cf0b7201b425a83e908025804b888a61110257ba036d6c5168206f4517824300da4cac26783c30df2052c0ad83a5031a1fc4aca925b16d901b60de85b921da4ae42794069801a3f0c1e18095009602b400f80a9011606f4b6281bb0c7a01a45a5809f167a11749aa856b0b8e01dc52e40698c7a170437c86cb0e4a01a452984010e1a01b45a340698b821b2c39286b90c7a0be4b62859108ba01a403c80778e1a01da03cc45d0c7a196437c859114a2238c501913b099e16240978243117205340a7936709a2172c554407794b22ce4200896d025d01a635c82f90cb21be42e380971252287c12196951d2e227443f807680cf2c8c5878b31165a29f431e845d0d720be404a8a1d078a00342b58a4f01ce2c8438680971651016e054808b003e012c056805b15f22bd45758a7915ce1bd432c86cb001a5b14574913b099e22e40128aee80b7022c00f8095015a016c0068181037a577202dcb31165a29f450e921f001a0fbc20b404b9fbe012c04581bb2b3a02ea025cfdf08ea01e402d9655012a007c054808b2bb63f7402582eb03ee103c1b4820d0bf60294777404b9fba1a8423695db01520c2c04a80ad00d219b4104952b049e1c4c9cd819503e20dcc94480671986012a05dcfff118902b600680bd003e02ec054800d015a0c0404a86590dea002424683e32b562b9c50e8b2d164618dc5938b0f04861b2c84c85c508ba186205ec48d02be59f205dc08b003e02d60048b30815b0fdc6ec401f801a02d45af85c52b562c6424686370c46186c1f18095015a022c5b98b6f0d9602a437d81bd017a100405d9555167659e400f40bd812a28a452d80171f961174aed8b4881772d7c1808b6f0d961c342008b672aaa2ef4a95912b00b62d2205ac095145202b4579808b16e62dbc36580a915120be41e286b92532296c0588b49001a039c59d80970e1a2d9a058d5db001902b6054960f001902a600680a901570f740ae92328153022cb8580a915ea2b1c5b08b6f07da4bc42e28659117622dc7ec80ab015a025451540ad899a5a54586845b0abe052c9e740ab81165c2c0548af516de2b1c97888b916c20bec37a899d17a62a2c00481c28153003404580950396022c05486b72e1619640e18181081a06f400485b90b8212d40db40a995de17ac56040a78e8a022c3a6409f812a28ac120824314ba497c57a4035806a004a04dc2f90d724432048c0091501023e0ae800c81171d0404c800c810b24d456240718cb20f1417c86b903b227040388bb50a8a0e0c07984bf097a339a03fc45d04860be42e286b90d961bd4342936710f2156c839407d84860f1491a807110d2052c3e4818701162562038c2f9246a090c1e2964080db19b40f9406baa360aea032d6c5001901667ec860b26ae297c04a8a0280af0324171404f868e0cca00cc019215100ae01581a31f7a093c129830d217101260738a4e808705740214011871e3d02006c9d5001a01b44e689c9002206044e780491396006c4ed8659227622dc83d9175138e1d2c9d64049809200344e480110302273c295806d139a00544eb94f9138e15d47f08058809300344e48011030201b44e6804901fa0162008c00d0a5601b44e489d90022012429e806113ae074c9c489d28093006c917401193b2) (q (ReplayFast.packedGroup 6 0x2ac545802d01460f6401b82d5213a2c6c0598031115a1af40568a5d0cb618ec16a8c8522620a6414d8ebd1aaa4fe419c88fa816715e4ab98b4a815b0f6482a90eb2bd62b1c1f4970b23aa15e40b98b4a8157028c054c08f2a31027683d87550139029e3318034814b15dc1df40a3806e0b0204fc0af0019009601b802480e72fa483785fe80c71224031405380e609d2000c00100a50116000804481330004126409780025c0a007c001001d0256000823c811b00040f1408b8002279a044c0010f85021e00083888107000410140818002119203fc001079d01f600085e680f30004040407780022df2039c00122c901c6000874880df00045b1406d800228b2034c0011639019e000894c80c70004564405f80022e3202dc001175101660008ae280af00045d8405580022bda028c00116f101360008b70808f0004546404380022a62020c0010ca500ee0008b2e806f0004053403580022d62019c001169900b60008b7480530be437988b9116e44343aa860680370004023401780022cfa002c0010131000e00087490099000600680d90002025400d8a1d00662822000c003012a04f400d8003000200140048a7f02ea0102002c095000a2dca001c00100061bec390802d006a006c00b8b2b0d8218541e183e3005229fc53c8a8b0b0a00342f58a7700e60bd409280e71475005e3908016806b1c840018b25008600ce00183e30c2900b6000802d0cb218fc37a80b1000600ccad5800916462c3c22e80a3097206fc40d886309025aac12e80588067006c3908003005229fc53e8a850b0a1b0430a8a8b002a46b44b1402d80062c940048042805302c400d8a80804b0bac01a40178162018a000c0030002015402140018002005c00d8a7c802f000401295ab165a2cac4768b0e8003006c05883a90036005c0148041151200045458a850a5e1b3cb0189ac805356ac0048b1916be45d441f8b6f10a21adc82740178daa160c360801b09fa025400b872f108645d421294d52b560f0c1ee8a09150a29e439586450486015c0e288b714ee00343e38fd9073e0e8c17f82fd029e00a42b594f114761c3454340298b06133c4168037108645d43ab845f0ab2069c3a882132c221da4298852d291201443ae822304d1005e00d8029002e28ec1f783f114f20034b078a76802f0fa40048dd9002d00a639086c109fa000c01481bb22ea210c94b86d50b0622f485a805a805319b400d86fb0c9a56ac2318161005229e44dd863507da093c53b803300ce00b40ac84ac806f00ec01b851280b7006c5444059a7c62c9a021c00300362a0a020c01b151d007e2bb80b6800b0014006401b801a025400d8a2b00062d5caed8b4b003e03645bb804100b6185457a83c305f2049452e804316d21c34563805787da53d47ed885a8087025400d8a2b219a1f8c5b0404180362cb2011c74b1f65007e2c2800516ed006e00d80d90019006e04a806d0d960034020806900b201e400d8a19003e010c577401f8a5e007a00dc06d00f2016403480950d9602c400686b9003628842c28a1d144a171402b8a1f0a5e133c011405789b200ac03b8a26803701b403c801b12462cac0388b26804b02c4591401b81620c5400d86c105f201b403c800d00d2016414b805700be133434584cf00fa5b6c012806e80fb161412186f508ba192c073870d03562ce2012c6c10df610bc59b8025020501be073842480bf01e403685850d72021c006806900b21c345ae40578b0a0be436586f50d72171403e899f138a0f1412182f9099a135c26a807f0f8a1fc442b895922ae0e94037855700be1f741c1838500ae138c3eb405f884e017cb6c407f909e09fa03ec5c51172223415740798082025403680b100062c945118b4315da0f143a58b55275a19645198b1500fe2d4202cc041012a01b4365800300b2288c57685b314a9016602c804100da1b2c0588a6f00f22bac0e78a4480f30164036804101622a744cf801680b3010404a88b71fb201640018a2315da14549ab4059808201b4058805900f22a74575407980b201b445c86cb00f20fbc527807d14a2133c2238a5680fb1b0404a8a0309b20abc52b40798082025450c8ae70d8201e402088b910a21ae4041405980da22dc45c885100821b2c35c807d00b2020e8278ae880b33f6404a800300b101f603688b71fb20254365800300fa01669ab8059143a06b4392407d8082025450c8ae70d8201e626c82af15dd01a6020800306fe070c36080790a5614bc8fe806880f3010404a840d00fa0df403c88bb224e48d4560407980060104036837f016201e415e407d800601b4020837f01620af436586b90dde22547e28079933e072a020c0b1008101de374865d219a22ec0d888b880e71ba4190406d80da02540018a2f163e2d6c0588b4f0aea5c2c03b8b410dd2003408e83150df62d9459881d90d8213640aa88970a7e01cc6c14077800602c45a78b5b00da2c7c4768b7280db000c3a593ad166101a657485eb1575000600189eb0002425a033c42f2db5018e090805b800642fa021c6b926ea48d200dc01b15d60106021800c8037000c00d825b16862d14b90804100b6208cac388f91791016e5a283c505f22192020c6450b8a2d2c35c892f078a090c17c86f9169e1b2c91a8bc910ca217c4349127044e0e143b287c9113a03bc13386eb0a6e) (ReplayFast.packedGroup 6 0x2b2c30790d6803b01cc00e8c31001612d421391da80570fa457040298b96172460b8bfc8027172c2e48bf70366303a005c021011a2c7c010800b001a0574390802b0e96004c1f48fcd04aa010401487230079004e009800c8057002c0068031006e009c014c2eb0051004e587800900d218ec00587210e9600ac00981a1162a2c4c53d8ab70d7a21d2009c00b0e421d2c01587210e96002c00980fb01063dc2009c7210e96002c009905f172d00ae0ae88a700f60fec07d8029972e004a005c02100162b94034863b161e0024021804c8017002c058802b16221624589400b801a11c402d800b15ca01a407380211622590c36a84cf161e00a4004820a80570034073805a801701a45728b1b0d6a002c1f78a4d001a016c587802b162a01a49c88fff162500ae0738b10801701a4572805b0056028c19d807900be2a4c5458a97249622ec45c912710e221440388539152a190441394ff1372468c00587e480e3017c0348ae50056028c545924b11722144365862b0dd5017e015805f1622016c390868f00e201dc011407180b600ac02f8b110e4201c203cc05b00be43a45884071927a01c4645402b80b6017c58886e900f22c945ab802b21d22e1a015c4d9210622ec45c887110a200ac5c2407980be2c442c2800d2c462c4a02fc05f0b12161c0588b8280bf2c3c0348ae501461b543958b151172214402f8a8b0c56413a02fc05b09fa01a457286d50e5622dc2228b151172214458d86b5178e4e441bc860507860f7c3f78a310296030202dcab715ca05b458d404595160f2c0164003813e1d2c0188003009601141608585113d015e973958a809b0e4c5264043878e024a018c0a90042023c04f803123160c24b854031806218ac15d804301560f6402b804c80b3133c309848e80af092c05a404d963602cc8ea8ac6808702ac021804d07b200c43159511277e22dc3aa95572ae62d12018c24b016a015c02c805b0dae0aec02f863d001a43acb4e83e9006213da02bc00500b6013435c865900ae003487581bd07d200dc0f589e880af015c02dc09f00a1015e15d8069057601ec02b863d01420fa403c934e80af027c02b805b00be2d5c22e8575037e218c9ac404d808e082c545809f05760f64055957300fa1fe44528fc5277e2a3a021c2bb009a1ad435c8042809b092c02680b5aa760032026c005009a2684055c3e9014343ac006404d813e0aec58f4007950a0aec02680370126001a026c6391516013405083c3016a468c2ec842703aa126424384b505aa159c4408755015502d61e18639109e22ac055c709008d014e029800d249e02aa04cc099013b00dc004817c81330264046800d07f602743a580bb15cd027600695db01320034046809d016a002400683fb2aca2b9458286590d5a2baa05ac3fb0c763f7c05a956502262b945788657006e02ec38c9381016d02d625a80af806e066a04ec099001a02741fd8054815702ec01d40998132002401d409d806e014a04cc08d016a0fa4004865902c62872046c00f0019022e36a85890d7a0d22031cb4f15d6138455e4005803e00144f9401f93e65c2c04c8823119a022c315801f017e095c03187270119007eb8580991046022c4c48071003d0266aed89f2811b16241a4802080c7095c4f9808b011a018c54586b50b8226249c880af2e15018e046808b0d7a018c15d8971110e5c2caf589f280c7022c1e58a2b06fa018a046c08b011a0f1c4c2409588c6130c4af849327f212bc3328fef2ac500a635e802881270254055404d8d6a0262015c6b70c8d00860498b7300422b1404e800d018601348eb830902ba429c927918b16760f0c52d80c716de1624b1b402181262dcc015800d013a06f40ae802107aa060a010c00d013a00ac01380210056030c02686f31656296c1058b670cc20fc44998b3b099e1624b7888b9103e2d7a010c00d013a00ac01380c3009a031459d8a5b0416133c35e8020818b2cac015800d017f00dcb5c409d95e60274595802b001a5b1402690df017e2b14270820a817f024c5b9409d81262dcc01b802b001a06f48c08b3b009a2dbc35a80c3110e2c62049c005001902161e5820a805700340028b2b018a00340428b6f00562dcc02686b50186024c04e8fd72aae02fc2bb8707018e072c0358b18817f0ae451b806b171102764528fc5013a0ae456c815d210e018453989072a6a23d482f409d8186161404e409381862a8c2c28093114a3f1404ed0cd00c22d9a049c0c3017e0132015c085018a0034061804d01260274555802b116e1d5405fc52715490276062800d010a024c5b9804d0186475c2c2802b116e02741e38af28057030c5b785850ce643343308b670056296a049d1d7009a02fc5d68aa31616190c0738a72810b01c45b780c509b2003427e80c3009a0c5404280c90aee024c15c40c9818a003403880c9010a07fa064c4d9190e0742042c90d23ae01c4061854f07aa5574042821916e627d47604093823a024c0e840c5801a001406240c794720132062cb3b009a031435d8b5e818b2d54061804d0aee3f3c5b940c38bb62d22060d47d09b60cac99883df09f227f45cf40bf809a19045d540bd801a057c01940bb8012006a03ec07d0af215ec54f40b7aaae2c8a056c009057502ae0468a808147182c45b83c70c2243647e84031814600c403d8b4a8063))) (q (ReplayFast.packedGroup 5 0x4008808116460d5422e96cf0051004600680170002004c058800b002228842bc835508ba5b3c2c28a1f017e288a008c009001a005c00080130162002c00a80110032007c2bc845d2d9e00dc01280270175007e01b80bb004e012a00cc6590162002c00b863b0106007c04886bd0031007e00b835508ba5b3c2c28b3480332d0c4798b32802b000400980b10016005c1df83cb010a0d542c28a82802300240068013016200dcb5c80bb0106475c00280108003004c058800b169e2cc40068a2f002a2d0400b8009151e0f2c0004015802e15e45178009151e48644528ffb107622b422e917511e22d6c0a581bd002a009c0159538802b005c2bc8a2f0c76298417596fd0cb609040ed40138162002c00b863b0de600c400c8b4f12a62cc457c857908ba00240218a8f0d7a0be438788ab114a20ec00680151682133c8ba88f12b2a2d6c0a58b6d037a004c01c803f0fcd005600c8b310062002400b8af900860034000d70b09b21ba4b62811d000200542914019806202c400b863b005a00645408aeb00c6190c5298247001a005c31d932d114a3f144558851115a218c438864314a61af432c840121ae2d1c2e386d3219a1aa4266801f0dd246845a5401f9666142cb1994f6803300b400b86590062002c31d83550aca1614006802f15d229fc59a84e10c8606f455d8a510802567c123963b29ee056400f8018805f005c31d8031005a002c32c8565001a00cc1aa85850af200d405f8a83157e00bc4ca4035ad8a039c5ab80870a2a0ef2019ca7d15ce2c84270864300922ae2016c0170cb202c4005800901022c8c1aa856500531614590806116521874596401f840a04440a84017801a003c01680510076002402386b9002e007c01988bb224e218c9ac800b00de01fc01e401f802e00ec01b80352d72003200bc02d0076002402386b900a21b2c32c803700ce005c02d8035009a22e442886ed003e014c018805500820be435c86cb0dea133c02c809b001a052c0de802880b7005c01680510a5e161c933806e8067267c01980bd0ae5013689d8041816200ca01ec009008e175c91a842701fe01b2011c03d0082008c3d491cb1641008e2c88022808318ec2c8874b25da3ecc2bb8b4f0cb201042e98b4a808315dc004804c807b18ec2c8874b007a3ecc020800925da02445a786bd0cb223cc026c0a515b602b457540418b221d2c7d987a92b3a003201ec5910e960fd2001c5910a9e15dc001401d8aee164457c8097151e2d9435e82f90b8a190463b88ad114a449c431800d00421d2c00e8b6d007a29840cf80390aba3eca01ec8a5107622b44318577048e044c5a0805d10fa) (q (ReplayFast.packedGroup 4 0x435c00340098006024459140078e222d1a002c00301622baa001c0010006002c0028aed00260032002c007001200dc006815d23ae00141c78064801300c404e92250019001e04f854f0002005c231801500120aec00c84c3000e287c53f8fd7114a3f14465922f21520092003c0010576196489d8589117622dc3aa801114fa003c00340118eaa005c7eb80111439006600b8003166a029c0458a828013000c0048b2507aa0c0c004800108c64a1c26180570032025412894e5230e05dc02785b8803342a404e4015813e000c5ad8015013e2cc200ac001250e027c517801700122a3c5818b6480231d5400b8001250e00240078a09144a01d4515400f802e1b54004862b069219647eb8a8518b60112001c001002e0034007806b02ba000c82f890701720fec11596d50349003e006800b0002005c007801115f1001e00080071411002e000800d0016004e26180ae801700341cc800b0026153c007874b0176000400b8b310cfe008a009c00d001e1d2c1cc800b01762c92005c00d001e000423183990a9e005c00585770112470c5ad8009000e12d432c804304ed002e006800f0e96000400b863b00162d6c5928009000e321c32186ab14a9002e0068399001e000400b800b00231614011400b802e2cc4004801c80030234058800b002e) (ReplayFast.packedGroup 2 0x42000400293a1000a001c00680090006005c5108a811fae22b489392351689002604c9214800f00c4002c0b1011a00140018001002e2d3c003874b250e2884924960b0019001e0468003169e196400280170c762d2c15e8009062a0f1c321932d00360ef452988ad001a0fa4123887110c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36714 : (runProg 6 (evenMask 217) (s36714,get4 s36714 0) p36714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h15 h32 h42 h52 h64 h74 h78 h96 h100 h103 h110 h111 h114 h120 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s36714 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z943,(R Z5050 u15 15),Z943,Z943⟩,⟨Z1596,Z6298,Z1596,Z1596⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7405,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3827,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,(R (R Z5344 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1948,(R (R Z6690 u110 110) u111 111),Z1948,Z1948⟩,⟨(R u57 Z2917 57),(R Z7520 u52 52),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),(R (R Z4318 u32 32) u96 96),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1265 121),(R (R Z5548 u42 42) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2191,Z6902,Z2191,Z2191⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7671 u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4614,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1404,(R Z5670 u42 42),Z1404,Z1404⟩,⟨(R (R Z2374 u14 14) u42 42),Z7209,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3412,(R (R Z7812 u110 110) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5119 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),Z6362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2740 117),(R Z7431 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3866,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1137,(R Z5393 u120 120),Z1137,Z1137⟩,⟨(R u103 Z2010 103),Z6753,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2937 121),Z7582,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z541,(R (R (R Z4430 u32 32) u42 42) u96 96),Z541,Z541⟩,⟨Z1310,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1310,Z1310⟩,⟨(R Z2237 u111 111),(R Z6945 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3211,(R (R Z7687 u52 52) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4682 u114 114) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1470,(R Z5792 u120 120),Z1470,Z1470⟩,⟨Z2467,(R Z7244 u110 110),Z2467,Z2467⟩,⟨Z3469,(R (R Z7840 u52 52) u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z5215,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1790 u39 39),(R Z6486 u52 52),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2758 53),Z7455,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4056 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1167,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1167,Z1167⟩,⟨(R Z2052 u39 39),Z6818,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2978 121),(R (R Z7631 u64 64) u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R (R Z5624 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2275,(R Z7000 u64 64),Z2275,Z2275⟩,⟨Z3293,(R (R Z7729 u64 64) u110 110),Z3293,Z3293⟩⟩,⟨⟨(R u78 Z799 78),(R Z4959 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨(R Z2506 u110 110),(R (R Z7290 u52 52) u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R (R Z5246 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u53 Z1891 53),(R Z6557 u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),(R Z7480 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4202 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R Z5500 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z6854 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),(R Z7648 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4502 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1378,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1378,Z1378⟩,⟨Z2316,Z7177,Z2316,Z2316⟩,⟨Z3353,(R (R Z7768 u52 52) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z891,(R Z4995 u15 15),Z891,Z891⟩,⟨Z1544,Z6170,Z1544,Z1544⟩,⟨(R Z2634 u52 52),(R Z7340 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z954,(R (R Z5075 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1600 u96 96),Z6322,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u53 Z2724 53),Z7415,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3833,Z225,Z225⟩,⟨Z1122,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1122,Z1122⟩,⟨Z1962,(R (R Z6702 u52 52) u111 111),Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R Z7544 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,Z4336,Z493,Z493⟩,⟨(R u121 Z1274 121),Z5559,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6906,Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7675 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4626 u114 114),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R Z1420 u32 32),(R Z5689 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,Z7221,Z2413,Z2413⟩,⟨Z3418,(R Z7821 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1724,Z6422,Z1724,Z1724⟩,⟨(R u117 Z2745 117),Z7436,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3875,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1151,(R Z5408 u120 120),Z1151,Z1151⟩,⟨(R (R u103 Z2024 103) u111 111),Z6780,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u121 Z2941 121),(R Z7596 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,(R (R Z4435 u32 32) u96 96),Z546,Z546⟩,⟨Z1325,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1325,Z1325⟩,⟨(R Z2241 u111 111),(R Z6970 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3233 u64 64),Z7699,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4714 u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1474,(R Z5835 u124 124),Z1474,Z1474⟩,⟨Z2476,(R Z7256 u64 64),Z2476,Z2476⟩,⟨Z3475,(R (R Z7844 u52 52) u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3750,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z5227,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z6494,Z1805,Z1805⟩,⟨(R u53 Z2762 53),Z7462,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4088 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,(R (R Z5441 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2071,Z6823,Z2071,Z2071⟩,⟨Z2999,Z7636,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1353,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1353,Z1353⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7021 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7740 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4981 u15 15) u32 32) u42 42) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1509,(R Z6018 u111 111),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7296,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3783,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1100,Z5278,Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z6594 u52 52),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7484 u52 52) u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z387,(R Z4242 u124 124),Z387,Z387⟩,⟨(R Z1229 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),(R Z6867 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3041 121),Z7655,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4562 u42 42),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1386,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1386,Z1386⟩,⟨Z2321,Z7189,Z2321,Z2321⟩,⟨Z3372,(R Z7786 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z911,(R (R (R Z5017 u15 15) u42 42) u120 120),Z911,Z911⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨Z2646,(R Z7352 u64 64),Z2646,Z2646⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3645,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z964,Z5093,Z964,Z964⟩,⟨(R Z1604 u96 96),(R Z6337 u111 111),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u53 Z2729 53),(R Z7422 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z253 u2 2) u14 14),Z3841,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1126,Z5355,Z1126,Z1126⟩,⟨(R Z1971 u110 110),Z6716,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7563 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z525,Z4364,Z525,Z525⟩,⟨(R u121 Z1280 121),(R (R Z5589 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6920,Z2212,Z2212⟩,⟨Z3197,(R Z7679 u111 111),Z3197,Z3197⟩⟩,⟨⟨Z736,(R Z4638 u124 124),Z736,Z736⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5757 u42 42) u120 120),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2454,Z7230,Z2454,Z2454⟩,⟨Z3425,(R (R Z7832 u52 52) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z5130,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6454,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u117 Z2750 117),(R Z7442 u52 52),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u103 Z316 103),Z3879,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1158,Z5424,Z1158,Z1158⟩,⟨(R (R u103 Z2028 103) u111 111),Z6787,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u121 Z2945 121),(R Z7616 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4440 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1336,Z1336⟩,⟨Z2249,Z6977,Z2249,Z2249⟩,⟨Z3242,(R Z7717 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4726 u124 124),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1481,(R Z5872 u124 124),Z1481,Z1481⟩,⟨Z2498,(R Z7276 u52 52),Z2498,Z2498⟩,⟨Z3493,(R (R (R Z7849 u52 52) u110 110) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3757,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),(R Z6528 u52 52),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),Z7468,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4112 u15 15) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1180,Z5476,Z1180,Z1180⟩,⟨(R u57 Z2097 57),(R Z6827 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),(R Z7640 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4466 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1368,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1368,Z1368⟩,⟨Z2297,(R Z7026 u64 64),Z2297,Z2297⟩,⟨Z3319,(R Z7755 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6042,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7318 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,(R Z5289 u124 124),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z6638 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7488 u52 52) u64 64),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5516 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2183 u110 110),(R Z6874 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z7659 u64 64),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨Z640,(R Z4586 u42 42),Z640,Z640⟩,⟨Z1390,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1390,Z1390⟩,⟨(R Z2346 u110 110),Z7194,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3378,(R (R Z7793 u64 64) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R Z916 u114 114),(R Z5028 u15 15),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1571,Z6246,Z1571,Z1571⟩,⟨Z2658,(R Z7387 u64 64),Z2658,Z2658⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5102 u32 32) u96 96),Z969,Z969⟩,⟨(R u1 Z1668 1),(R Z6346 u64 64),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2736 53),Z7427,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3860,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1130,Z5361,Z1130,Z1130⟩,⟨(R Z1976 u110 110),(R Z6730 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2933 121),Z7572,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z532,Z4386,Z532,Z532⟩,⟨Z1299,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1299,Z1299⟩,⟨Z2223,Z6938,Z2223,Z2223⟩,⟨Z3206,(R (R Z7683 u52 52) u110 110),Z3206,Z3206⟩⟩,⟨⟨Z743,Z4656,Z743,Z743⟩,⟨Z1447,(R Z5766 u42 42),Z1447,Z1447⟩,⟨Z2459,(R Z7237 u64 64),Z2459,Z2459⟩,⟨Z3441,(R Z7836 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5179 u114 114) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨(R u53 Z2754 53),Z7448,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u103 Z327 103),Z3883,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1163,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1163,Z1163⟩,⟨Z2044,(R Z6803 u111 111),Z2044,Z2044⟩,⟨(R u57 Z2950 57),(R (R Z7627 u110 110) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1340 u74 74),(R (R Z5620 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2261,(R Z6981 u64 64),Z2261,Z2261⟩,⟨Z3259,(R Z7722 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4927 u15 15) u42 42),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1495,Z5974,Z1495,Z1495⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7286 u64 64),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3761,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,(R (R Z5242 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1836 4),Z6545,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),(R Z7476 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4140 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1189,(R Z5490 u120 120),Z1189,Z1189⟩,⟨(R u121 Z2112 121),(R Z6837 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3013 57),Z7644,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4482,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1374,(R (R Z5636 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2304,(R (R Z7036 u52 52) u64 64),Z2304,Z2304⟩,⟨Z3339,(R Z7761 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z882,(R (R (R Z4989 u15 15) u32 32) u96 96),Z882,Z882⟩,⟨(R u78 Z1534 78),(R Z6086 u110 110),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2582 u52 52),Z7333,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3805,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,(R (R Z5327 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1937,(R Z6666 u52 52),Z1937,Z1937⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7508 u110 110),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4298 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5520 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6880 u64 64) u110 110),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7665 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4606 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1394,(R (R Z5652 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2356,(R Z7201 u64 64),Z2356,Z2356⟩,⟨Z3385,(R Z7801 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z938,(R Z5035 u15 15),Z938,Z938⟩,⟨Z1592,(R Z6278 u110 110),Z1592,Z1592⟩,⟨Z2665,Z7399,Z2665,Z2665⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z944,(R (R Z5060 u32 32) u96 96),Z944,Z944⟩,⟨Z1597,Z6302,Z1597,Z1597⟩,⟨(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R Z7409 u52 52),(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3828,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R (R Z5345 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1951,(R (R Z6694 u52 52) u110 110),Z1951,Z1951⟩,⟨(R u57 Z2918 57),(R Z7529 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R Z4320 u32 32) u96 96),(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R u121 Z1268 121),(R Z5549 u42 42),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6903,Z2194,Z2194⟩,⟨Z3158,(R Z7672 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4616,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1409,Z5680,Z1409,Z1409⟩,⟨Z2402,(R Z7211 u110 110),Z2402,Z2402⟩,⟨Z3413,(R (R Z7813 u52 52) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z5120 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),Z6378,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2741 117),(R Z7432 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1141,(R Z5399 u120 120),Z1141,Z1141⟩,⟨(R u103 Z2013 103),(R Z6762 u52 52),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2938 121),(R Z7586 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z543,(R (R (R Z4431 u32 32) u42 42) u96 96),Z543,Z543⟩,⟨Z1315,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1315,Z1315⟩,⟨(R Z2238 u111 111),(R Z6956 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3230,(R Z7693 u110 110),Z3230,Z3230⟩⟩,⟨⟨(R Z754 u111 111),(R Z4686 u114 114),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1471,Z5797,Z1471,Z1471⟩,⟨Z2469,(R Z7246 u52 52),Z2469,Z2469⟩,⟨Z3470,(R (R Z7841 u64 64) u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5218 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1791 u39 39),(R Z6488 u52 52),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2759 53),(R Z7457 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,(R (R Z5438 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u103 Z2058 103),Z6819,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2979 121),(R (R Z7632 u52 52) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,(R (R Z5625 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2281,(R Z7005 u110 110),Z2281,Z2281⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7730 u52 52) u111 111),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4966 u15 15) u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1500,Z5989,Z1500,Z1500⟩,⟨Z2507,(R (R Z7291 u64 64) u111 111),Z2507,Z2507⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,(R Z5268 u42 42),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6561 u52 52),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2843 117),(R Z7481 u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4203 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),(R Z5506 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6855 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3038 121),(R Z7649 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4506,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1379,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1379,Z1379⟩,⟨Z2318,Z7182,Z2318,Z2318⟩,⟨Z3355,(R Z7774 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z892,(R Z5000 u15 15),Z892,Z892⟩,⟨(R u78 Z1545 78),Z6174,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2635 u52 52),(R Z7341 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z956,Z5088,Z956,Z956⟩,⟨(R Z1601 u96 96),Z6326,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2725 53),Z7417,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3835,Z228,Z228⟩,⟨Z1123,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1123,Z1123⟩,⟨Z1963,(R (R Z6708 u64 64) u111 111),Z1963,Z1963⟩,⟨(R u57 Z2926 57),(R Z7555 u52 52),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4356 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1276 121),(R Z5568 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z6911,Z2200,Z2200⟩,⟨(R Z3181 u64 64),(R Z7676 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z732,Z4632,Z732,Z732⟩,⟨Z1422,(R Z5696 u114 114),Z1422,Z1422⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7225 u52 52),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3420,(R Z7825 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1734 u2 2) u42 42),Z6426,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R u117 Z2747 117),Z7438,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3876,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1153,(R Z5414 u120 120),Z1153,Z1153⟩,⟨(R (R u103 Z2025 103) u111 111),Z6781,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u121 Z2942 121),Z7599,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R (R Z4436 u32 32) u96 96),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨Z1327,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u120 120),Z1327,Z1327⟩,⟨Z2242,Z6971,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7703 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R Z4718 u120 120),Z758,Z758⟩,⟨Z1476,(R (R Z5839 u114 114) u120 120),Z1476,Z1476⟩,⟨(R Z2477 u64 64),Z7259,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3488,(R (R Z7845 u64 64) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3753,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z5228,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z1808 103),(R Z6517 u110 110),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2763 53),(R Z7464 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4094 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,(R (R Z5442 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R Z2082 u100 100) u120 120),Z6824,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3000 57),Z7637,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,(R (R Z4462 u32 32) u96 96),Z599,Z599⟩,⟨Z1358,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1358,Z1358⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7023 u110 110),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7747 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1518,(R Z6021 u52 52),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7299,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3536⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,⟨Z1101,(R Z5282 u124 124),Z1101,Z1101⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6600 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2847 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4248,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5513 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2131,(R Z6871 u111 111),Z2131,Z2131⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7656 u110 110),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z637,(R (R Z4574 u42 42) u120 120),Z637,Z637⟩,⟨Z1387,(R (R Z5645 u32 32) u96 96),Z1387,Z1387⟩,⟨(R (R Z2342 u110 110) u111 111),Z7190,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3373,(R Z7790 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5019 u15 15) u42 42),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1564,(R Z6218 u110 110),Z1564,Z1564⟩,⟨Z2647,(R Z7361 u64 64),Z2647,Z2647⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,Z5094,Z966,Z966⟩,⟨Z1659,(R Z6342 u52 52),Z1659,Z1659⟩,⟨(R u53 Z2731 53),Z7423,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),Z3854,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1127,Z5356,Z1127,Z1127⟩,⟨(R Z1972 u110 110),Z6719,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2930 121),(R (R Z7564 u52 52) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z526,(R (R Z4370 u32 32) u96 96),Z526,Z526⟩,⟨Z1282,(R (R Z5590 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2215,Z6933,Z2215,Z2215⟩,⟨Z3199,(R Z7680 u52 52),Z3199,Z3199⟩⟩,⟨⟨Z737,(R Z4640 u124 124),Z737,Z737⟩,⟨(R Z1444 u124 124),(R Z5759 u42 42),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2455,Z7232,Z2455,Z2455⟩,⟨Z3427,(R Z7833 u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z5131,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6455,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u117 Z2751 117),(R Z7443 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z321,Z3880,Z321,Z321⟩,⟨Z1160,(R Z5427 u120 120),Z1160,Z1160⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6789 u110 110),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2946,(R Z7621 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z4442 u32 32) u96 96),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨(R Z1337 u74 74),(R (R Z5617 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2250,(R Z6978 u110 110),Z2250,Z2250⟩,⟨Z3244,Z7718,Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4908 u15 15) u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1484,Z5914,Z1484,Z1484⟩,⟨Z2499,(R Z7281 u52 52),Z2499,Z2499⟩,⟨Z3495,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z6533,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7472 u52 52),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4118 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,(R Z5478 u124 124),Z1181,Z1181⟩,⟨(R u57 Z2099 57),(R Z6828 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3010 57),(R Z7641 u52 52),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4467 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1370,(R (R Z5633 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2299,(R (R Z7031 u110 110) u111 111),Z2299,Z2299⟩,⟨Z3323,(R Z7757 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z859,(R (R (R Z4986 u15 15) u32 32) u96 96),Z859,Z859⟩,⟨Z1531,Z6054,Z1531,Z1531⟩,⟨Z2579,Z7320,Z2579,Z2579⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3792,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1107,(R Z5294 u120 120),Z1107,Z1107⟩,⟨(R u117 Z1917 117),(R Z6646 u52 52),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7499 u52 52),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4278,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5517 u32 32) u96 96) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6876 u52 52),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7661,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z641,Z4592,Z641,Z641⟩,⟨Z1391,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1391,Z1391⟩,⟨(R Z2347 u111 111),Z7196,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3380,(R (R Z7794 u52 52) u111 111),Z3380,Z3380⟩⟩,⟨⟨Z917,(R Z5029 u15 15),Z917,Z917⟩,⟨(R (R Z1574 u15 15) u32 32),Z6253,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2660,(R Z7390 u52 52),Z2660,Z2660⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5115 u32 32) u96 96),Z970,Z970⟩,⟨(R u65 Z1689 65),(R Z6348 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2737 117),Z7428,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨Z1132,(R (R Z5378 u42 42) u120 120),Z1132,Z1132⟩,⟨(R u103 Z2004 103),Z6749,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2934 121),(R Z7574 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z535,(R Z4410 u124 124),Z535,Z535⟩,⟨(R u10 Z1300 10),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2224,Z6940,Z2224,Z2224⟩,⟨(R Z3207 u110 110),(R (R Z7684 u64 64) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z745,Z4668,Z745,Z745⟩,⟨Z1450,(R Z5772 u42 42),Z1450,Z1450⟩,⟨Z2461,Z7238,Z2461,Z2461⟩,⟨Z3443,(R (R Z7837 u110 110) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1787 u39 39),(R Z6477 u110 110),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2755 53),(R Z7449 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨Z1164,(R (R Z5434 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2046,(R Z6804 u52 52),Z2046,Z2046⟩,⟨(R u57 Z2951 57),(R (R Z7628 u52 52) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1341,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1341,Z1341⟩,⟨(R Z2264 u42 42),Z6986,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3260 u111 111),(R Z7726 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1496,Z5981,Z1496,Z1496⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7287 u110 110) u111 111),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R u53 Z2810 53),(R Z7477 u52 52),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4174 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1192,Z5493,Z1192,Z1192⟩,⟨(R u121 Z2115 121),(R Z6838 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3014 57),Z7645,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4486,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1375,(R (R Z5637 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2308,Z7173,Z2308,Z2308⟩,⟨Z3341,(R Z7762 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z885 u2 2),(R (R (R Z4990 u15 15) u32 32) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1535,(R Z6094 u52 52),Z1535,Z1535⟩,⟨(R Z2584 u52 52),Z7337,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3806,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z5340 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1939,(R Z6668 u52 52),Z1939,Z1939⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7510 u52 52),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4302 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5522 u42 42),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6881 u52 52) u111 111),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4608 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,(R Z5663 u42 42),Z1396,Z1396⟩,⟨Z2362,Z7204,Z2362,Z2362⟩,⟨Z3386,(R Z7805 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z940,(R (R Z5036 u15 15) u114 114),Z940,Z940⟩,⟨Z1593,(R Z6286 u52 52),Z1593,Z1593⟩,⟨(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),Z7400,(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z948,(R Z5069 u120 120),Z948,Z948⟩,⟨Z1598,Z6306,Z1598,Z1598⟩,⟨(R u53 Z2721 53),(R Z7410 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1120,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1120,Z1120⟩,⟨Z1954,(R (R Z6697 u64 64) u110 110),Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R Z7530 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),Z4322,(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1270 121),(R Z5550 u42 42),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2195,Z6904,Z2195,Z2195⟩,⟨Z3175,Z7673,Z3175,Z3175⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4618,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1410,(R Z5687 u114 114),Z1410,Z1410⟩,⟨Z2404,(R Z7213 u52 52),Z2404,Z2404⟩,⟨Z3415,(R (R Z7814 u64 64) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,(R Z6394 u52 52),Z1706,Z1706⟩,⟨(R u117 Z2742 117),(R Z7433 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨Z1146,(R (R Z5404 u114 114) u120 120),Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z6767,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2939 121),(R Z7587 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z544,(R (R (R Z4432 u32 32) u42 42) u96 96),Z544,Z544⟩,⟨Z1316,(R (R (R Z5610 u32 32) u42 42) u96 96),Z1316,Z1316⟩,⟨Z2239,(R Z6957 u52 52),Z2239,Z2239⟩,⟨Z3231,(R Z7695 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R Z755 u111 111),(R Z4698 u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1472,Z5818,Z1472,Z1472⟩,⟨Z2472,(R Z7247 u64 64),Z2472,Z2472⟩,⟨Z3471,(R (R Z7842 u52 52) u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3746,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1802 103),(R Z6492 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2760 53),(R Z7459 u52 52),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1172,Z1172⟩,⟨(R u103 Z2060 103),Z6821,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2982 121),Z7633,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1349,Z1349⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7007 u52 52),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7731 u64 64) u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4972 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1505,Z6002,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7292 u52 52) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R (R Z5273 u42 42) u120 120),Z1093,Z1093⟩,⟨(R u117 Z1903 117),(R Z6562 u52 52),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7482 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4204 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1209,(R (R Z5509 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2125 121),(R Z6860 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7650 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4510,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1381,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1381,Z1381⟩,⟨Z2319,(R Z7186 u52 52),Z2319,Z2319⟩,⟨Z3357,(R Z7778 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z895,(R (R Z5013 u15 15) u42 42),Z895,Z895⟩,⟨(R u78 Z1546 78),Z6186,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,(R Z7342 u64 64),Z2639,Z2639⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5089 u32 32) u96 96),Z958,Z958⟩,⟨(R Z1602 u96 96),Z6330,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u53 Z2726 53),(R Z7419 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),Z3837,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1124,(R (R Z5350 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1966,(R (R Z6710 u52 52) u64 64),Z1966,Z1966⟩,⟨(R u57 Z2927 57),(R Z7556 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4358 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1277 121),Z5571,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z6915 u52 52),Z2207,Z2207⟩,⟨(R Z3182 u64 64),(R Z7677 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z733,(R Z4634 u120 120),Z733,Z733⟩,⟨(R Z1441 u96 96),(R Z5705 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2425 u15 15) u39 39),Z7227,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3422,(R (R Z7828 u52 52) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z6442 u52 52),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R u117 Z2748 117),(R Z7440 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3877,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1155,(R (R Z5418 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u103 Z2026 103),Z6782,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2943 121),Z7600,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4438 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1329,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1329,Z1329⟩,⟨Z2247,Z6972,Z2247,Z2247⟩,⟨(R Z3235 u64 64),(R Z7704 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4722 u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1478,(R Z5849 u120 120),Z1478,Z1478⟩,⟨(R Z2478 u64 64),(R Z7261 u110 110),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3489,(R (R Z7847 u64 64) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3754,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1815 u100 100),(R Z6521 u111 111),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2787 117),(R Z7465 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4100 u15 15) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,(R Z5465 u42 42),Z1178,Z1178⟩,⟨Z2083,(R Z6825 u110 110),Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z7638,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z618,(R (R Z4463 u32 32) u96 96),Z618,Z618⟩,⟨Z1364,(R (R Z5630 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7024 u111 111),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7753 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6022 u52 52),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7301,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6622 u52 52),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7486 u52 52) u111 111),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R Z4262 u32 32) u96 96),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R Z1231 u120 120),(R (R Z5514 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2164,(R Z6872 u52 52),Z2164,Z2164⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7657 u111 111),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z638,(R (R Z4576 u42 42) u120 120),Z638,Z638⟩,⟨Z1388,(R (R Z5646 u32 32) u96 96),Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u111 111),Z7191,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3375,(R (R Z7791 u110 110) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z914 u114 114),(R Z5021 u15 15),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1566,(R Z6226 u52 52),Z1566,Z1566⟩,⟨Z2648,(R Z7368 u52 52),Z2648,Z2648⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5095,Z967,Z967⟩,⟨(R u1 Z1663 1),(R Z6344 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),Z7424,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3858,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1128,(R Z5357 u114 114),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z6725,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2931 121),(R (R Z7566 u52 52) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z529,(R (R Z4372 u32 32) u96 96),Z529,Z529⟩,⟨Z1288,(R (R Z5591 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2217,Z6934,Z2217,Z2217⟩,⟨Z3202,(R Z7681 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z739,Z4646,Z739,Z739⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5761 u42 42),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2456,Z7233,Z2456,Z2456⟩,⟨Z3428,(R Z7834 u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5134 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1763 u114 114),Z6456,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2752 117),Z7445,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u103 Z322 103),Z3881,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1161,(R Z5428 u124 124),Z1161,Z1161⟩,⟨Z2030,(R Z6791 u52 52),Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7625 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R (R Z4443 u32 32) u96 96),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨(R Z1338 u74 74),(R (R Z5618 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2252,(R Z6979 u111 111),Z2252,Z2252⟩,⟨Z3246,(R Z7719 u110 110),Z3246,Z3246⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4914 u15 15),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1485,(R Z5947 u52 52),Z1485,Z1485⟩,⟨Z2500,(R Z7282 u64 64),Z2500,Z2500⟩,⟨Z3496,(R (R (R Z7851 u52 52) u64 64) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3759,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z6537,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,Z7474,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R Z4120 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z5481,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),(R Z7642 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4468 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1372,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1372,Z1372⟩,⟨Z2300,(R (R Z7033 u64 64) u110 110),Z2300,Z2300⟩,⟨Z3331,(R Z7758 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z864,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z864,Z864⟩,⟨(R u78 Z1532 78),Z6061,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2580,(R Z7330 u52 52),Z2580,Z2580⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3801,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1110,Z5297,Z1110,Z1110⟩,⟨Z1924,(R Z6658 u110 110),Z1924,Z1924⟩,⟨(R Z2882 u52 52),Z7502,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4282,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1235,Z1235⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6878 u110 110) u111 111),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7663 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z651,Z4596,Z651,Z651⟩,⟨Z1392,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1392,Z1392⟩,⟨Z2350,(R Z7198 u110 110),Z2350,Z2350⟩,⟨Z3382,(R (R Z7795 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z924,(R (R Z5032 u15 15) u120 120),Z924,Z924⟩,⟨Z1590,Z6270,Z1590,Z1590⟩,⟨Z2661,(R (R Z7394 u64 64) u110 110),Z2661,Z2661⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5117 u32 32) u42 42) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),Z6358,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2738 117),Z7429,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3862,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1134,(R Z5386 u120 120),Z1134,Z1134⟩,⟨(R u103 Z2007 103),Z6750,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2935 121),(R Z7576 u52 52),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z538,(R (R Z4423 u32 32) u96 96),Z538,Z538⟩,⟨(R u10 Z1302 10),(R (R Z5596 u32 32) u96 96),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2225,(R Z6942 u110 110),Z2225,Z2225⟩,⟨(R Z3208 u110 110),(R (R Z7685 u52 52) u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z748,Z4670,Z748,Z748⟩,⟨Z1459,(R (R Z5779 u42 42) u120 120),Z1459,Z1459⟩,⟨Z2463,Z7240,Z2463,Z2463⟩,⟨Z3445,(R (R Z7838 u52 52) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R (R Z5209 u32 32) u96 96),Z1018,Z1018⟩,⟨(R Z1788 u39 39),(R Z6478 u110 110),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2756 53),(R Z7451 u52 52),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1165,(R (R Z5435 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2047,(R Z6805 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2953 57),(R (R Z7629 u64 64) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4450 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1343,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1343,Z1343⟩,⟨Z2269,(R Z6990 u52 52),Z2269,Z2269⟩,⟨(R Z3261 u111 111),(R (R Z7727 u110 110) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4945 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1497,Z5982,Z1497,Z1497⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z7288 u52 52) u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1079,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1079,Z1079⟩,⟨(R u53 Z1879 53),Z6549,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z7478 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4178 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1195,(R (R Z5495 u114 114) u120 120),Z1195,Z1195⟩,⟨(R u121 Z2117 121),(R Z6847 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3015 57),Z7646,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4490 u114 114),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1376,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1376,Z1376⟩,⟨Z2310,Z7174,Z2310,Z2310⟩,⟨Z3351,(R (R Z7765 u64 64) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z4992 u15 15) u42 42),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u78 Z1536 78),(R Z6098 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2585,Z7338,Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3823,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R (R Z5342 u32 32) u42 42) u96 96),Z1116,Z1116⟩,⟨Z1942,(R Z6672 u64 64),Z1942,Z1942⟩,⟨(R u57 Z2914 57),(R Z7511 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5542 u42 42),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,(R (R Z6882 u64 64) u111 111),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7667,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4610 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1398,(R Z5664 u42 42),Z1398,Z1398⟩,⟨(R (R Z2370 u14 14) u42 42),Z7205,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3388,(R Z7806 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z941,(R Z5040 u15 15),Z941,Z941⟩,⟨Z1594,(R Z6289 u64 64),Z1594,Z1594⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),Z7401,(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,Z5073,Z952,Z952⟩,⟨Z1599,Z6309,Z1599,Z1599⟩,⟨(R u53 Z2722 53),Z7411,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R (R Z5347 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1957,(R (R Z6700 u64 64) u110 110),Z1957,Z1957⟩,⟨(R u57 Z2921 57),(R Z7537 u52 52),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),Z4334,(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1271 121),Z5552,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,⟨(R Z3179 u64 64),(R Z7674 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4624,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R Z1415 u32 32),Z5688,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2407,Z7220,Z2407,Z2407⟩,⟨Z3417,(R (R Z7817 u52 52) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5122 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z6409,Z1712,Z1712⟩,⟨(R u117 Z2744 117),Z7434,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3874,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1148,(R Z5406 u114 114),Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z6779,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2940 121),(R Z7595 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z545,(R (R Z4434 u32 32) u96 96),Z545,Z545⟩,⟨Z1319,(R (R (R (R Z5611 u32 32) u42 42) u96 96) u114 114),Z1319,Z1319⟩,⟨(R Z2240 u111 111),(R Z6969 u52 52),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7696 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),Z4706,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1473,Z5822,Z1473,Z1473⟩,⟨(R Z2475 u64 64),(R Z7255 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3472,(R (R Z7843 u110 110) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3749,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z5225 u42 42),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z1803 103),Z6493,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2761 53),(R Z7460 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1174,Z1174⟩,⟨(R u103 Z2065 103),Z6822,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z2998 u114 114) u124 124),Z7635,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1351,(R (R Z5627 u32 32) u96 96),Z1351,Z1351⟩,⟨(R Z2290 u100 100),(R Z7008 u64 64),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7732 u52 52) u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1507,(R Z6014 u110 110),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7295,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3782,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R Z5274 u42 42) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1905 117),(R Z6568 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),(R (R Z7483 u110 110) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,Z4220,Z384,Z384⟩,⟨Z1211,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2126 121),(R Z6862 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3040 121),(R Z7651 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4558 u42 42),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1384,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1384,Z1384⟩,⟨Z2320,Z7188,Z2320,Z2320⟩,⟨Z3359,(R Z7785 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z901,(R (R Z5014 u15 15) u42 42),Z901,Z901⟩,⟨(R Z1548 u96 96),Z6193,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2645,(R Z7351 u52 52),Z2645,Z2645⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,Z5090,Z961,Z961⟩,⟨(R Z1603 u96 96),(R Z6333 u110 110),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2728 53),(R Z7421 u52 52),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),Z3839,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1125,(R (R Z5351 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1969,(R (R Z6712 u52 52) u64 64),Z1969,Z1969⟩,⟨(R u57 Z2928 57),(R (R Z7562 u52 52) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4362,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z5588 u32 32) u42 42) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6916 u64 64),Z2210,Z2210⟩,⟨Z3183,(R Z7678 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z734,(R Z4636 u120 120),Z734,Z734⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5753 u42 42),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2426 u15 15) u39 39),Z7228,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3424,(R (R Z7829 u64 64) u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1743,Z6453,Z1743,Z1743⟩,⟨(R u117 Z2749 117),(R Z7441 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨Z1157,Z5423,Z1157,Z1157⟩,⟨(R (R u103 Z2027 103) u111 111),Z6785,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u121 Z2944 121),(R Z7603 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4439 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1335 u74 74),(R (R (R Z5615 u32 32) u42 42) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2248,Z6976,Z2248,Z2248⟩,⟨Z3237,(R Z7710 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4724 u124 124),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1479,(R (R Z5854 u114 114) u124 124),Z1479,Z1479⟩,⟨Z2497,(R Z7263 u52 52),Z2497,Z2497⟩,⟨Z3491,(R (R Z7848 u52 52) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3756,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),(R Z6526 u52 52),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),(R Z7466 u52 52),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4108 u15 15) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1179,(R Z5468 u42 42),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z6826 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z7639 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z619,(R (R Z4464 u32 32) u96 96),Z619,Z619⟩,⟨Z1367,(R (R Z5631 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2295,(R Z7025 u52 52),Z2295,Z2295⟩,⟨Z3317,Z7754,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4984 u15 15) u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6028 u64 64),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7305 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,(R Z5288 u120 120),Z1104,Z1104⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6630,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2875,(R (R Z7487 u64 64) u111 111),Z2875,Z2875⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R (R Z4264 u32 32) u96 96),(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5515 u32 32) u96 96) u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2176,(R Z6873 u64 64),Z2176,Z2176⟩,⟨(R Z3075 u64 64),(R Z7658 u52 52),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z639,(R Z4584 u42 42),Z639,Z639⟩,⟨Z1389,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u111 111),Z7192,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3376,(R (R Z7792 u52 52) u110 110),Z3376,Z3376⟩⟩,⟨⟨(R Z915 u114 114),(R Z5022 u15 15),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1568,(R Z6232 u64 64),Z1568,Z1568⟩,⟨Z2649,(R Z7386 u52 52),Z2649,Z2649⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,Z5097,Z968,Z968⟩,⟨(R u1 Z1666 1),(R Z6345 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2735 53),Z7426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3859,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1129,Z5358,Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z6729 u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2932 121),Z7568,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨Z1290,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1290,Z1290⟩,⟨Z2219,Z6935,Z2219,Z2219⟩,⟨(R Z3205 u110 110),(R (R Z7682 u110 110) u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z742,Z4654,Z742,Z742⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5764 u42 42) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2458,(R Z7234 u110 110),Z2458,Z2458⟩,⟨Z3430,(R Z7835 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3730,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5174 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6466,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2753,Z7447,Z2753,Z2753⟩⟩,⟨⟨(R u103 Z323 103),Z3882,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1162,(R (R Z5431 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2042,(R Z6792 u64 64),Z2042,Z2042⟩,⟨(R u57 Z2948 57),(R Z7626 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R (R Z4444 u32 32) u96 96),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨(R Z1339 u74 74),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2259,(R Z6980 u52 52),Z2259,Z2259⟩,⟨(R Z3258 u111 111),(R Z7721 u52 52),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4924 u15 15) u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1487,Z5970,Z1487,Z1487⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7285 u52 52),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3498,(R (R (R Z7852 u52 52) u64 64) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3760,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z6541,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R Z7475 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4138 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,Z5489,Z1186,Z1186⟩,⟨(R u57 Z2102 57),(R Z6835 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3012 57),Z7643,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4478,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1373,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1373,Z1373⟩,⟨Z2302,(R (R Z7035 u64 64) u111 111),Z2302,Z2302⟩,⟨Z3337,(R Z7759 u110 110),Z3337,Z3337⟩⟩,⟨⟨Z879,(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),Z879,Z879⟩,⟨Z1533,Z6078,Z1533,Z1533⟩,⟨(R Z2581 u52 52),Z7332,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3803,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R (R Z5314 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1935,(R Z6662 u111 111),Z1935,Z1935⟩,⟨(R Z2883 u64 64),Z7506,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u74 74),(R (R Z6879 u52 52) u110 110),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7664 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4598 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1393,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1393,Z1393⟩,⟨Z2351,(R Z7200 u52 52),Z2351,Z2351⟩,⟨Z3384,(R (R Z7796 u52 52) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z935,(R Z5034 u15 15),Z935,Z935⟩,⟨Z1591,(R Z6277 u110 110),Z1591,Z1591⟩,⟨Z2663,(R (R Z7397 u52 52) u64 64),Z2663,Z2663⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z5118 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),Z6361,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2739 117),(R Z7430 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3863,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1135,Z5390,Z1135,Z1135⟩,⟨(R u103 Z2009 103),Z6752,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2936 121),(R Z7577 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z540,(R (R Z4424 u32 32) u96 96),Z540,Z540⟩,⟨(R u10 Z1305 10),(R (R Z5597 u32 32) u96 96),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R Z2236 u111 111),(R Z6944 u52 52),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3209 u110 110),(R (R Z7686 u64 64) u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z752,(R (R Z4678 u114 114) u120 120),Z752,Z752⟩,⟨Z1469,(R Z5781 u42 42),Z1469,Z1469⟩,⟨Z2465,Z7242,Z2465,Z2465⟩,⟨Z3446,(R (R Z7839 u64 64) u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨Z1789,(R Z6482 u111 111),Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R Z7452 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1166,(R (R Z5436 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2050,(R Z6816 u52 52),Z2050,Z2050⟩,⟨(R u57 Z2955 57),(R (R Z7630 u52 52) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4452 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1344,(R (R Z5623 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2272,(R Z6991 u64 64),Z2272,Z2272⟩,⟨(R Z3263 u111 111),(R (R Z7728 u52 52) u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1498,Z5983,Z1498,Z1498⟩,⟨(R Z2505 u111 111),(R (R Z7289 u64 64) u110 110),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1087,(R (R Z5245 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z6553 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),(R Z7479 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4196,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1198,(R Z5499 u120 120),Z1198,Z1198⟩,⟨(R u121 Z2119 121),(R Z6852 u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3036 121),Z7647,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4494,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1377,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1377,Z1377⟩,⟨Z2313,Z7176,Z2313,Z2313⟩,⟨Z3352,(R (R Z7767 u64 64) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z888 u2 2),(R Z4994 u15 15),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u78 Z1543 78),(R Z6100 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2613,(R Z7339 u110 110),Z2613,Z2613⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3826,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R (R Z5343 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1945,(R Z6682 u52 52),Z1945,Z1945⟩,⟨(R u57 Z2916 57),Z7512,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4310,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u57 Z1254 57),(R Z5543 u42 42),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2190,(R (R Z6883 u52 52) u64 64),Z2190,Z2190⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7670 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4612 u124 124),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1403,(R Z5665 u42 42),Z1403,Z1403⟩,⟨(R (R Z2371 u14 14) u42 42),Z7207,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3390,(R Z7807 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z942,(R Z5041 u15 15),Z942,Z942⟩,⟨Z1595,Z6294,Z1595,Z1595⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z7403,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36714 ok36714)
