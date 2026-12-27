import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 1026922976333217820) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 114359142055956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646745) (lf 3506547) (lf 1646745) (lf 1646745)) (node (lf 131403384938639) (lf 136351925076026) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1022435873809694758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941733) (lf 108862389141536) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 9150593962542034059310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 186922882859028) (lf 7010429357724455305228) (lf 186922882859028) (lf 186922882859028)) (node (lf 8523817079) (lf 120958627856440) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 1008923973335646294) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 9371972922318135263308) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (lf 3178765))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 1008923970718318620) (lf 1400995) (lf 1400995)) (node (lf 15638077641) (lf 1022413882503069718) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 7305757412386998288406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 139651802185806) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434573) (lf 1022435875017654328) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 104464611000356) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516071190675) (lf 837765192095219717) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 8265105214304626065460) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7674566187574735667212) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371723990) (lf 972880879913992252) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 123156108083344) (lf 1080989262411497477) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612656) (lf 8855446079352376918102) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709823778976) (lf 972855591146553358) (lf 123709823778976) (lf 123709823778976)) (lf 3211543))) (node (node (node (lf 1613957) (lf 3342687) (lf 1613957) (lf 1613957)) (node (lf 15906250917) (lf 1144040757645852700) (lf 15906250917) (lf 15906250917)) (node (lf 42336231399437) (lf 1044959918455324698) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 87971265249306) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198713999) (lf 102258473926661) (lf 113811198713999) (lf 113811198713999)) (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (node (lf 132506252353743) (lf 1044959921273897028) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 990896382766727206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797335) (lf 963869282075574277) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115755) (lf 8265060181606887161914) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 107761535320076) (lf 8120967257) (lf 8120967257)) (node (lf 9187586568371679461560) (lf 8560181070686570725444) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274414891845003001860) (lf 1144046255204073479) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778626117) (lf 9371981942711529554020) (lf 6778626117) (lf 6778626117)) (node (lf 130307766132933) (lf 7010483405318030360596) (lf 130307766132933) (lf 130307766132933)) (lf 3326241))) (node (node (node (lf 335897) (lf 3228009) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 112162266251316) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1022408385884373028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 91270202834976) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 11678048302) (lf 5436088337) (lf 5436088337)) (node (lf 11363464596172608782356) (lf 9150422825756193669166) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1728595) (lf 1044959922616074328) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 8560181059691454447664) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1035930177802911802) (lf 12416458905) (lf 12416458905)) (node (lf 855786745484361882) (lf 8486529196882861523002) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832787611) (lf 7305586271203111387150) (lf 14832787611) (lf 14832787611)) (node (lf 140204243271870) (lf 972891875030270032) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 127005338427555) (lf 927837185984806940) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1022425976460066828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 96766955749396) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3293509) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 927853678659469340) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1022420479438716948) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 14765162516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 123158993305676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 1022420481317765168) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 120957017243680) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 16107044869) (lf 14161191059) (lf 14161191059)) (node (lf 3825623079) (lf 8855473078959908634670) (lf 3825623079) (lf 3825623079)) (node (lf 52232775720983) (lf 990873291277369356) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 7305766440476973973564) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537050976269) (lf 1080981567239487574) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796044462) (lf 9372026965513663807564) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332287299617) (lf 7674692289463813898254) (lf 53332287299617) (lf 53332287299617)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 1117010363385823260) (lf 12550791339) (lf 12550791339)) (node (lf 5167996995) (lf 1022431474689376278) (lf 5167996995) (lf 5167996995)) (node (lf 136904835915945) (lf 103364159832086) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132503030849681) (lf 131955757547606) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750395977) (lf 1022425979681292348) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 127554355527716) (lf 17114718415) (lf 17114718415))) (node (node (lf 98966046916740) (lf 1026916381478387758) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119913) (lf 8486511179185817124916) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 990882087370522636) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264484920) (lf 14765490236) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3422855203) (lf 1144039658134208517) (lf 3422855203) (lf 3422855203)) (node (lf 103366442483872) (lf 9371981935014948159574) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 127552879132686) (lf 843875) (lf 843875)) (lf 3326231))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 12684927117) (lf 98967723868206) (lf 12684927117) (lf 12684927117)) (node (lf 12249124496039062568972) (lf 1022413883174158368) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909411) (lf 104463939911706) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 112159246352412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 139654083887216) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 124809335324742) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 118758396592166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410069) (lf 1026919677798285319) (lf 3825410069) (lf 3825410069)) (node (lf 11584825526706189451290) (lf 7896134307331279798330) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930391) (lf 118756651761676) (lf 136904298930391) (lf 136904298930391)) (node (lf 25502253116) (lf 8560226106682844512324) (lf 25502253116) (lf 25502253116))) (node (node (lf 12148088997) (lf 12482723868) (lf 12148088997) (lf 12148088997)) (node (lf 125907840344261) (lf 9372026979807314968678) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 990879888884105236) (lf 130307497435301) (lf 130307497435301)) (lf 3309861))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 125356405981236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 1022424878559035428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986468854513834) (lf 7969822190140798730272) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11879456911) (lf 12483338298) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 8855355985369596788782) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761491) (lf 1859804) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 14765391920) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1144016568860000314) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9372062984415078187066) (lf 4094124061) (lf 4094124061)) (node (lf 14765605018) (lf 6493974567954688507918) (lf 14765605018) (lf 14765605018)) (node (lf 3162371) (lf 13959413840) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583082487942) (lf 1035923578652311580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 124803965763596) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 7674692292762348781588) (lf 135805324288167) (lf 135805324288167)) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 12416589993) (lf 1035940071326973980) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 120956211978260) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 7969714098252183502870) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 136353133035596) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074416656582) (lf 124809335144496) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927759) (lf 127554087092256) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 16643981319) (lf 12013756563) (lf 12013756563)) (node (lf 3825524759) (lf 8264979113515059462196) (lf 3825524759) (lf 3825524759)) (node (lf 52232641372183) (lf 5903651734897633214476) (lf 52232641372183) (lf 52232641372183)) (node (lf 974951) (lf 882808887366418492) (lf 974951) (lf 974951))) (node (node (lf 53328528777233) (lf 1144031961552699399) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819308721) (lf 8486466157483194499150) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401054597152) (lf 8560145012202737745934) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293455))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669925) (lf 1080987063388209180) (lf 11879669925) (lf 11879669925)) (node (lf 1679563) (lf 10067140630) (lf 1679563) (lf 1679563)) (node (lf 136904835899561) (lf 108861718052886) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13758472331) (lf 139647037456389) (lf 13758472331) (lf 13758472331)) (node (lf 1974449) (lf 126458870415456) (lf 1974449) (lf 1974449)) (node (lf 101553310987325458780586000) (lf 12617277500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 96768163708966) (lf 1974385) (lf 1974385))) (node (node (lf 10256777027746147745798) (lf 1144009971790233646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 8855464075059188760628) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 96766418878476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 114361960628286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476983971) (lf 1080990363332509798) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 82473304375316) (lf 1892579) (lf 1892579)) (lf 3375389))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 846773498378748044) (lf 117659421818926) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 112713566560397) (lf 1022424878290599968) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 114359544709146) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 125353386082332) (lf 1140973581) (lf 1140973581)) (node (lf 837768498751226002) (lf 8412526041208705155118) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353737) (lf 1022435876628267088) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 8560118009296671146032) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5973155865) (lf 1116991671687872519) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 8265105217603160948794) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 9396011020) (lf 136904298930377) (lf 136904298930377)) (node (lf 25502253116) (lf 14765555780) (lf 25502253116) (lf 25502253116))) (node (node (lf 8412526037914533249156) (lf 15033171996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1022399588180606988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8707908163813707907236) (lf 7231862348601457147924) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440943))) (node (node (node (lf 1187973) (lf 3408241) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 139650057355316) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 846764697184600096) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 13825064965) (lf 14026940557) (lf 14026940557)) (node (lf 134702859493557) (lf 8486430111093989425198) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 5903597691702104670220) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 103366441533496) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 1080976069681348684) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 9150512914241415659596) (lf 1548475) (lf 1548475)) (node (lf 15034196172) (lf 90169483231246) (lf 15034196172) (lf 15034196172)) (node (lf 3514795) (lf 127557845188696) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 927840484519739420) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1022413881966198798) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 8560136008302017871892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1026933971449659420) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 9932922900) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487591464) (lf 96767089967126) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 125358150811726) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416623758) (lf 1022420481854636088) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449731119) (lf 7010591500505180471332) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946329107) (lf 17046683655) (lf 1946329107) (lf 1946329107)) (node (lf 11437512784544570687526) (lf 8265060178308352278580) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 103367511405016791359471638) (lf 84671790792716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 891816086621175868) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297089471455625232) (lf 1026943869403299936) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090977) (lf 9150666037728258162766) (lf 12685090977) (lf 12685090977)) (node (lf 123709622460577) (lf 882783598598979598) (lf 123709622460577) (lf 123709622460577)) (lf 3227925))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 11476967565) (lf 1117018059967332380) (lf 11476967565) (lf 11476967565)) (node (lf 13893197963) (lf 1022420479841370138) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 10067099670) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961448974183116652550) (lf 95666571690012) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1044959920871243838) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 7305757421183091310630) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117657945956486) (lf 918833285130780677) (lf 117657945956486) (lf 117657945956486)) (node (lf 16711622809) (lf 9150620987438333214772) (lf 16711622809) (lf 16711622809)) (node (lf 6510288983) (lf 846753702068322316) (lf 6510288983) (lf 6510288983)) (node (lf 136904835801273) (lf 12751454270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528894275619) (lf 1144040758115811430) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 9371981940512506298464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 990876590349172756) (lf 57731139018789) (lf 57731139018789)) (lf 3211553))) (node (node (node (lf 598023) (lf 3424615) (lf 598023) (lf 598023)) (node (lf 1062952877562298508) (lf 131953073193006) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912724033677) (lf 124805307940896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 10335535130) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 139646903238684) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 7896044228741662457902) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855378520966094717072) (lf 15235416144) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 104465416306736) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 918836583665713157) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221098) (lf 8412724206189379584058) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1117015867454570648) (lf 666610816484802574) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1720444884563509310) (lf 972886377472131142) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6912598055) (lf 16643981340) (lf 6912598055) (lf 6912598055)) (node (lf 56630687948871) (lf 1022408384273760268) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 6936723450620822208532) (lf 57731273252903) (lf 57731273252903)) (lf 3244337))) (node (node (node (lf 1253521) (lf 3359091) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 123157785346106) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 1022420480646676518) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 8560172043696106668064) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252850316) (lf 14362001415) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 8855401021365870575662) (lf 134702322458773) (lf 134702322458773)) (node (lf 186922882973764) (lf 5682263784414951669772) (lf 186922882973764) (lf 186922882973764)) (node (lf 16712114357) (lf 7969885253729721565240) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236557) (lf 1144027563976278094) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 8412724216084984234060) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418639) (lf 91268994875406) (lf 69825364418639) (lf 69825364418639)) (lf 3227913)) (node (node (lf 3825541157) (lf 1035926877187244060) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 15234875406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 107762072190996) (lf 62129454243941) (lf 62129454243941)) (lf 3473723))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 11342766245) (lf 1080966172666970140) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 118757188632596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 139650460008506) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 1044959919260631078) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941709) (lf 936836689732173856) (lf 1941709) (lf 1941709))) (node (node (lf 10134659219) (lf 15435874309) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 14765457464) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 1026938369496236039) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 9150621000632472748108) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 8560117990604973473806) (lf 53332690018385) (lf 53332690018385)) (lf 3195149))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 1532075) (lf 1026938369496236060) (lf 1532075) (lf 1532075)) (node (lf 15638143177) (lf 1022418280549646358) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 7674692293861860409366) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 123159664394326) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535523155985) (lf 1044959920468590648) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 108862657576996) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 837765197128482862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639541) (lf 9150548929844295155764) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 990879888347234316) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 118759872987196) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 1080989263820882020) (lf 1335331) (lf 1335331)) (node (lf 104466222612640) (lf 9371954913417183887446) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709555343520) (lf 118756785979406) (lf 123709555343520) (lf 123709555343520)) (lf 3227927))) (node (node (node (lf 122887) (lf 3375457) (lf 122887) (lf 122887)) (node (lf 12685025421) (lf 1117024657037197340) (lf 12685025421) (lf 12685025421)) (node (lf 44535388872717) (lf 15234973722) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 96767358402586) (lf 909421) (lf 909421))) (node (node (lf 113811198697611) (lf 102263507337244) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959840803) (lf 136354877866086) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573265) (lf 15235317828) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 104464745218086) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410071) (lf 1008905279020367877) (lf 3825410071) (lf 3825410071)) (node (lf 11584834534455804051498) (lf 8412634134196832010298) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901657) (lf 990900779068473356) (lf 8120901657) (lf 8120901657)) (node (lf 1121531562716496056) (lf 108864805060676) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11342749859) (lf 1144050653720461432) (lf 11342749859) (lf 11342749859)) (node (lf 97926681079912863791333380) (lf 9372026978707803340900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 7305631310497920057364) (lf 134705812644037) (lf 134705812644037)) (lf 3178789))) (node (node (node (lf 598057) (lf 3309929) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 113261777895476) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629901) (lf 1022413883442593828) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 7674638256163890004000) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 12080021509) (lf 5436219409) (lf 5436219409)) (node (lf 11363464594523139899412) (lf 9371783754641110941742) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 712787) (lf 14496325720) (lf 712787) (lf 712787)) (node (lf 2007267) (lf 108863462883376) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1080966172666970117) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 8855464078357723643962) (lf 1548349) (lf 1548349)) (node (lf 14832722075) (lf 82472901722126) (lf 14832722075) (lf 14832722075)) (node (lf 17114775742) (lf 8560262142076933308496) (lf 17114775742) (lf 17114775742))) (node (node (lf 783718705347707014) (lf 963865983540641820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118210990497987) (lf 1022431474018287628) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777095) (lf 7010591491709087449108) (lf 131407277777095) (lf 131407277777095)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 963882476215304220) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1022425976996937748) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 9932881940) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812045835) (lf 3449251) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 125358016593996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 1022424879364341808) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1044956070567280672) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (node (lf 3825623063) (lf 9371981913024715604014) (lf 3825623063) (lf 3825623063)) (node (lf 48934106488855) (lf 666609716973174796) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 855787289602146364) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020867438799962132) (lf 1080981567373705302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819341497) (lf 9372062994310682837068) (lf 12819341497) (lf 12819341497)) (node (lf 1585320401457315920) (lf 8560136005003482988558) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1144031961552699420) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 1022435872735952918) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803301) (lf 7674701301061115166742) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450153) (lf 136353804124246) (lf 1450153) (lf 1450153)) (node (lf 62128917192781) (lf 1022431477239513148) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 6789194543922755797030) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966248267908) (lf 1035923580733145134) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511308765289616048152) (lf 8855446060660679245876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270019068102) (lf 990883186882166796) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1693419988264353848) (lf 12617236540) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11208532131) (lf 1144039658604183652) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 9150666042126304673878) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 5903633724897170210836) (lf 811075) (lf 811075)) (lf 3162395))) (node (node (node (lf 1171591) (lf 3375461) (lf 1171591) (lf 1171591)) (node (lf 15906349221) (lf 102266258800686) (lf 15906349221) (lf 15906349221)) (node (lf 12249124497688531337228) (lf 1022418281220735008) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909387) (lf 8560181047596826542106) (lf 909387) (lf 909387))) (node (node (lf 927837190414786694) (lf 113258757996572) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 124807858077766) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 14765309990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 1035926879268028468) (lf 5972893717) (lf 5972893717)) (node (lf 11584834533905444192282) (lf 8265069188806141919290) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509721) (lf 120955675066380) (lf 123709622509721) (lf 123709622509721)) (node (lf 3113020) (lf 114362363281476) (lf 3113020) (lf 3113020))) (node (node (lf 15369314469) (lf 13690830876) (lf 15369314469) (lf 15369314469)) (node (lf 918844288368394372) (lf 9372063008604333998182) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705543946405) (lf 720657310548230164) (lf 134705543946405) (lf 134705543946405)) (lf 3162407))) (node (node (node (lf 1253511) (lf 3539307) (lf 1253511) (lf 1253511)) (node (lf 97318524510375) (lf 126455917625396) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 1022425978070679588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 101165807632416) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 12483354682) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 9371864819434403758126) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 127558583386206) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 11811930160) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397643) (lf 1144016568994218042) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094074909) (lf 8412643151291691417676) (lf 4094074909) (lf 4094074909)) (node (lf 120960373571738) (lf 7674566188674247294990) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260675) (lf 127557308317776) (lf 3260675) (lf 3260675))) (node (node (lf 1035923583015338118) (lf 1080959575597105180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393151171) (lf 1044959917515800588) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 7969840197942238478356) (lf 128108608413863) (lf 128108608413863)) (lf 3473719)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1080976068271767580) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 124809334915092) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 87970996813846) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 1369121227842846736) (lf 139651667968076) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 936862535504150670) (lf 1044959919931719728) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927727) (lf 91270471270436) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 4228276263) (lf 8855274923874838855732) (lf 4228276263) (lf 4228276263)) (node (lf 65427317907479) (lf 6936669403027247153164) (lf 65427317907479) (lf 65427317907479)) (node (lf 974935) (lf 107764756545596) (lf 974935) (lf 974935))) (node (node (lf 1297054836503805968) (lf 1144031962157006934) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819308705) (lf 8486511193479468286030) (lf 12819308705) (lf 12819308705)) (node (lf 123709890961617) (lf 104463134605326) (lf 123709890961617) (lf 123709890961617)) (lf 3326223))) (node (node (node (lf 106501) (lf 3178841) (lf 106501) (lf 106501)) (node (lf 12685025451) (lf 1144037459110920220) (lf 12685025451) (lf 12685025451)) (node (lf 13758980235) (lf 15234940950) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 114359276273686) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758505101) (lf 229383) (lf 13758505101) (lf 13758505101)) (node (lf 16174686353) (lf 131956428636256) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 15235252284) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 7674674288259443916838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879251) (lf 1144009971924451374) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614280873) (lf 9150611980239078457396) (lf 136901614280873) (lf 136901614280873)) (node (lf 1108004270018969750) (lf 101164465455116) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775325369) (lf 990910678028714046) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013854883) (lf 1117019159478976517) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8855464099248444571744) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 5903651739295679725588) (lf 1859779) (lf 1859779)) (lf 3490077))) (node (node (node (lf 139271) (lf 3506533) (lf 139271) (lf 139271)) (node (lf 1062952877965000868) (lf 123156980039726) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 121509793849485) (lf 1022425977802244128) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164704931299370) (lf 118757591285786) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 2214731791) (lf 126452897726492) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 8855247898978539700270) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 124808529166416) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 101166881374256) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 1144013269854748677) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 8855401027962940342330) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930329) (lf 127552744914956) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089087) (lf 13154107460) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 15301640220) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 1022401787203895308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 7305649324896429572116) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457327))) (node (node (node (lf 1253509) (lf 3441009) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 112162668904506) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784583) (lf 15235055652) (lf 52232238784583) (lf 52232238784583)) (node (lf 893029) (lf 103364830920736) (lf 893029) (lf 893029))) (node (node (lf 11879587985) (lf 13825064967) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 9371873826633658515502) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973368901) (lf 6493893502061884063756) (lf 5973368901) (lf 5973368901)) (node (lf 1728691) (lf 7674701319752812838968) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 9371873843126332932172) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001999) (lf 6936723447322287325198) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 1802334) (lf 3383707) (lf 3383707))) (node (node (lf 3825541159) (lf 963869282075574300) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1022420479036063758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 103364025614356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1035941170838618140) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 15234924564) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 7674674279463350894614) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 1450159) (lf 126457662455886) (lf 1450159) (lf 1450159)) (node (lf 1071970524325265550) (lf 1022421581366280248) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 8560118002699601379364) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946361877) (lf 17046757502) (lf 1946361877) (lf 1946361877)) (node (lf 11437512784544167936022) (lf 9371864822732938641460) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 103367511432038389123694614) (lf 6493974566855176880140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 108864268189756) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756950164750401552) (lf 1117015860944044039) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685025441) (lf 9372026966613175435342) (lf 12685025441) (lf 12685025441)) (node (lf 123709823844560) (lf 107761669537806) (lf 123709823844560) (lf 123709823844560)) (lf 3277077))) (node (node (node (lf 1155205) (lf 3244383) (lf 1155205) (lf 1155205)) (node (lf 12684976269) (lf 1144039658134208540) (lf 12684976269) (lf 12684976269)) (node (lf 1663171) (lf 1022425977399590938) (lf 1663171) (lf 1663171)) (node (lf 8855486620552901755048) (lf 127553416003606) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593089371192508422) (lf 98959536390149) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 434227) (lf 131956697071716) (lf 434227) (lf 434227)) (node (lf 132505178595533) (lf 12751495230) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 846767995719483430) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117657878806662) (lf 918833288956182580) (lf 117657878806662) (lf 117657878806662)) (node (lf 1116994424494424216) (lf 9371981916323250487348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8120901719) (lf 103363488743436) (lf 8120901719) (lf 8120901719)) (node (lf 1121531563521933528) (lf 127556100358206) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 55528894308389) (lf 1144040758250029158) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206660) (lf 84672327663636) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3244321))) (node (node (node (lf 204817) (lf 3457383) (lf 204817) (lf 204817)) (node (lf 1062952877964951692) (lf 136351119769646) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306960662733) (lf 1044959918857977888) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 127553684439066) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 139646432673799) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 8264979110216524578862) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906966672) (lf 120960775381080) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 7305793455477668479024) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844221082) (lf 8486511182484352008250) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117012018962432152) (lf 8559955861018387841038) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884026638398) (lf 14765572166) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88859811084653856798556166) (lf 17046683676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1022418279878557708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 91269397528596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260721))) (node (node (node (lf 1384593) (lf 3391859) (lf 1384593) (lf 1384593)) (node (lf 105015105904807) (lf 125356808634426) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232104501263) (lf 1022421580158320678) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 107762877497376) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 9371909855430677545006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 186922882973716) (lf 5903624713299868942348) (lf 186922882973716) (lf 186922882973716)) (node (lf 16443547829) (lf 114361557975096) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 1144027564110495822) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523341883) (lf 8486529206778466173004) (lf 8523341883) (lf 8523341883)) (node (lf 1576312652513853518) (lf 7674638246268285353998) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3260681)) (node (node (lf 7046766629) (lf 1080962874132037660) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 675621314609987604) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 891794096388620308) (lf 66527500755045) (lf 66527500755045)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 1116994970222805020) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 120956211937300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379454317793767374980) (lf 3375481) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 113263388508236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 15235072038) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 114359947362336) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 8855464071760653877294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 7305577262904345001996) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 12348801080) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 1026938371845161046) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325167) (lf 9371981929517390020684) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 101164599672846) (lf 53332690018337) (lf 53332690018337)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 1035945568885194780) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 1022420479572934678) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 7969840199041750106134) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702673) (lf 125358687682646) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434569) (lf 15235219512) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 14765293604) (lf 16040911055) (lf 16040911055))) (node (node (lf 83572884127876) (lf 963865983540641797) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639529) (lf 9371909858729212428340) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 720652912501719052) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 120958896291900) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 1117018060839911524) (lf 2617548835) (lf 2617548835)) (node (lf 104466222547104) (lf 8486529212276024311894) (lf 104466222547104) (lf 104466222547104)) (node (lf 1013430876934635680) (lf 14765113358) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277079))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 15906349233) (lf 1144046255204073500) (lf 15906349233) (lf 15906349233)) (node (lf 12249124497688531386436) (lf 1022407286104293408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893027) (lf 101165404979226) (lf 893027) (lf 893027))) (node (node (lf 783705509597364358) (lf 112155286536197) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959840787) (lf 139653412798566) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595473) (lf 1022431477910601798) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 108862791794726) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 1026919677798285317) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455804051482) (lf 8855355991966666555450) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 103972048137830297584074776) (lf 108861046964236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121530463204868280) (lf 7969930296323065118788) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12148056227) (lf 11677319196) (lf 12148056227) (lf 12148056227)) (node (lf 125907571876035) (lf 9372063007504822370404) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644005) (lf 7674566191972782178324) (lf 134705812644005) (lf 134705812644005)) (lf 3195173))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 117659824472116) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 1022418281489170468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 7969786161343779700768) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 12080685108) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 7600977388355065577518) (lf 103916265447603) (lf 103916265447603)) (node (lf 680003) (lf 15235481688) (lf 680003) (lf 680003)) (node (lf 2007251) (lf 114361021104176) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1080966174076698682) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504349) (lf 9371972912422530613306) (lf 33539064504349) (lf 33539064504349)) (node (lf 14765670602) (lf 8559982882616152113166) (lf 14765670602) (lf 14765670602)) (node (lf 17114710206) (lf 118761215164496) (lf 17114710206) (lf 17114710206))) (node (node (lf 8486285992611741450374) (lf 1008901980485435420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520195) (lf 1022435872064864268) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 101165002326036) (lf 131407277777063) (lf 131407277777063)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 1008918473160097820) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 1022431474555158548) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 127553281785876) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 126457528238156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 1022431476434206768) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 14765260832) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (node (lf 4228325415) (lf 9372026949020989390894) (lf 4228325415) (lf 4228325415)) (node (lf 52232641470535) (lf 81373255860236) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040503) (lf 104466221613116) (lf 1040503) (lf 1040503))) (node (node (lf 10478020865789331144716) (lf 1117010363385823239) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819341489) (lf 8265105228598277226574) (lf 12819341489) (lf 12819341489)) (node (lf 1585320401457315872) (lf 103363622961166) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1026943867054456860) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 124809334931478) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 104463671476246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 139652339056726) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 1022435875286089788) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 990888686185218086) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 1080959577006932014) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 9371954894725486215220) (lf 12416622761) (lf 12416622761)) (node (lf 972895731106496662) (lf 7674638245168773726220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543862660726840) (lf 127555966140476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11476967587) (lf 1144039658134208519) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 9372026971011221946454) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 6789077440436839301140) (lf 811043) (lf 811043)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 15906152589) (lf 112161863598126) (lf 15906152589) (lf 15906152589)) (node (lf 114912724082885) (lf 1022420480244023328) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 108861986488346) (lf 909355) (lf 909355))) (node (node (lf 927837190347636870) (lf 117656804573212) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824099) (lf 6862999539014284247086) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 1044959921408114758) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919390896) (lf 11140841510) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825475609) (lf 1080962875541815348) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559987) (lf 8412643141396086767674) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043081) (lf 1044956069225103372) (lf 136903762043081) (lf 136903762043081)) (node (lf 25502253116) (lf 8560262135479863541828) (lf 25502253116) (lf 25502253116))) (node (node (lf 125906229469349) (lf 13825064988) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1022395190134030348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 87970862596116) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162411))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 131953475846196) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854107422429315212) (lf 1022431475628900388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 7969840204539308245024) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 13690830853) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 8265069182209072152622) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1859678) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 127555160834096) (lf 2023603) (lf 2023603))) (node (node (lf 10404224881745549475850) (lf 1026932874152804428) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1423171021246464028) (lf 8486430127586663841868) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 14094516378) (lf 87970459942926) (lf 14094516378) (lf 14094516378)) (node (lf 3416479) (lf 14765719640) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 1144009971319816220) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 15234859020) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 990895282047123476) (lf 135805189808295) (lf 135805189808295)) (lf 3227961)))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 1144026463994478620) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 124804502634516) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 7674593214670058078230) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 117661569302606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 11811971120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 8560081973902582349860) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 17046683653) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228276247) (lf 9371783757939645825076) (lf 4228276247) (lf 4228276247)) (node (lf 103367511432038939215151174) (lf 7010456379322219577356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 7674737350748855124028) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756950164750401552) (lf 1026943869269082208) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819243169) (lf 9150593980134220103758) (lf 12819243169) (lf 12819243169)) (node (lf 123709890961569) (lf 7305793436785970806798) (lf 123709890961569) (lf 123709890961569)) (lf 3178773))) (node (node (node (lf 172037) (lf 3227993) (lf 172037) (lf 172037)) (node (lf 11879669901) (lf 1035953265466703900) (lf 11879669901) (lf 11879669901)) (node (lf 13893198019) (lf 1022405086678351898) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803241) (lf 118757322850326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918813498284261508) (lf 1105948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686377) (lf 136354475212896) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461164236816) (lf 1022431477373730878) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 8560118003799113007142) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83573018345606) (lf 837768490630152197) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614280857) (lf 9371972909123995729972) (lf 136901614280857) (lf 136901614280857)) (node (lf 1108003719927611542) (lf 7969840193544191967244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238745) (lf 118760007204926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8338730055520019054755) (lf 1117019160351539302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9371972933313251541088) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 6936669407425293664276) (lf 1859747) (lf 1859747)) (lf 3522845))) (node (node (node (lf 204807) (lf 3359079) (lf 204807) (lf 204807)) (node (lf 1062946280492531852) (lf 125356003328046) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121510062301381) (lf 1022435873407041568) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 120956614590490) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 131950321729564) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579221) (lf 9371756733043346669614) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906966728) (lf 1044959922079203408) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 103365904662576) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1144013270325116980) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 9150548933142830039098) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 5903624714399380570126) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1720444884563640414) (lf 127556503011396) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6912548903) (lf 15435874332) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 1022405085738827788) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 990882087907393556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178801))) (node (node (node (lf 1384581) (lf 3457393) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 113262180548666) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 104464342564896) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 13825531982) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 8265105211006091182126) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973368853) (lf 7674485122781442850828) (lf 5973368853) (lf 5973368853)) (node (lf 1108019663920054450) (lf 104465953177656) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102264984453258) (lf 1144026464598868044) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548469) (lf 8486466156383682871372) (lf 1548469) (lf 1548469)) (node (lf 69825498701911) (lf 990883187016384526) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 15571058792) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 1008905279020367900) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1022431474152505358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 104463537258516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 1080977167783411740) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15638012101) (lf 1022405086409916438) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 7969822184643240591382) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 131955220676686) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1022425979412856888) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 7010609514903689986084) (lf 17114734831) (lf 17114734831))) (node (node (lf 3557007381) (lf 810743593928343557) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 7896134304032744914996) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 6936696424625011425292) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 936852082894962748) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813465) (lf 1144037459580928096) (lf 15100813465) (lf 15100813465)) (node (lf 12416589985) (lf 9372062995410194464846) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 108861181181966) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293461))) (node (node (node (lf 1220741) (lf 3277151) (lf 1220741) (lf 1220741)) (node (lf 12685025445) (lf 1080990361923141660) (lf 12685025445) (lf 12685025445)) (node (lf 1663115) (lf 1022431474957811738) (lf 1663115) (lf 1663115)) (node (lf 9150634525732254580904) (lf 6936696432321592819738) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105863934074886) (lf 98964972404764) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 15235268670) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 103365233573926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 927840484519739397) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9150666023434607001652) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 104463000387596) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 7674737355146901635140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10773132748219717271556) (lf 1144046255204073477) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5167980613) (lf 9372063005305799114848) (lf 5167980613) (lf 5167980613)) (node (lf 13134568226422340206628) (lf 6789122476433113088020) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3277089))) (node (node (node (lf 335889) (lf 3178857) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 10738229280) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 90170691190816) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 139647037456412) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 8412553062806469427246) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906933904) (lf 124809335472216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 8560172052492199690288) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1026922976333217797) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844155546) (lf 8855446063959214129210) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150593986187843141784) (lf 81373390077966) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884494345342271550) (lf 13288325190) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 96218610196643) (lf 810743593928343580) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 1022420478901846028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 7969786154746709934100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309873))) (node (node (node (lf 1646737) (lf 3424627) (lf 1646737) (lf 1646737)) (node (lf 105015105904783) (lf 126456320278586) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 1022425978204897318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974509) (lf 7674737335355692335136) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8412724199592309817390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257321074708) (lf 6051198665889813790732) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 136355885383860) (lf 972878680890736696) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 15944730714125) (lf 1008923970718318597) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 8855464088253328293964) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576329145255452750) (lf 990888684574605326) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3293449)) (node (node (lf 3825606697) (lf 1144013269854748700) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 108861583835156) (lf 57731273498697) (lf 57731273498697)) (lf 3195197))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 1144016568389681180) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 1044956069761974292) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 117661435084876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 1022418282294476848) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 118757993938976) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 4228325427) (lf 9371972905825460846638) (lf 4228325427) (lf 4228325427)) (node (lf 52232775721031) (lf 7674512144379207122956) (lf 52232775721031) (lf 52232775721031)) (node (lf 991351) (lf 127555697705016) (lf 991351) (lf 991351))) (node (node (lf 33537319477261) (lf 1035945571099918422) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866543) (lf 9150666036628746534988) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 7010609502809062080526) (lf 53332689952801) (lf 53332689952801)) (lf 3260685))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1080981565829988380) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1022425977131155478) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 846759199626461206) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 126458199326806) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192783) (lf 1022421581634715708) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 11006623780) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 963865983540641799) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639513) (lf 8412724202890844700724) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 87970325725196) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264484952) (lf 1044956072446328892) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2885984291) (lf 1117018059967332359) (lf 2885984291) (lf 2885984291)) (node (lf 104465954111648) (lf 9371972927815693402198) (lf 104465954111648) (lf 104465954111648)) (node (lf 827491) (lf 9530228750) (lf 827491) (lf 827491)) (lf 3293463))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 15906250893) (lf 1144050653250650140) (lf 15906250893) (lf 15906250893)) (node (lf 12249124497688531386380) (lf 1022408385615937568) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892971) (lf 103364428267546) (lf 892971) (lf 892971))) (node (node (lf 927820697673220230) (lf 112159112134684) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 1022435875957178438) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 114360350015526) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214797333) (lf 1026919680013271092) (lf 2214797333) (lf 2214797333)) (node (lf 11584834534455803985946) (lf 9371864826031473524794) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709622509769) (lf 114358605185036) (lf 123709622509769) (lf 123709622509769)) (node (lf 3113068) (lf 936856480941473860) (lf 3113068) (lf 3113068))) (node (node (lf 15369281699) (lf 12080021532) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 9150666050922397696102) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 7969714097152671875092) (lf 128108474179749) (lf 128108474179749)) (lf 3260709))) (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 123157382692916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1022420480512458788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 96767761055776) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 12080701492) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 8412634127599762243630) (lf 101716973740197) (lf 101716973740197)) (node (lf 679955) (lf 1802339) (lf 679955) (lf 679955)) (node (lf 2007219) (lf 118759067680816) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1116994971095728186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124085) (lf 9372026955618059157562) (lf 4094124085) (lf 4094124085)) (node (lf 14765670554) (lf 84671925010446) (lf 14765670554) (lf 14765670554)) (node (lf 140204243271870) (lf 14765654096) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1035920284480454790) (lf 1026916379263352860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393167559) (lf 124809334849548) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288199) (lf 7010609506107596963860) (lf 135805324288199) (lf 135805324288199)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 1026932871938015260) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1022435872601735188) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 6789122477532624715798) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812062219) (lf 3506553) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 131955086458956) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1022435874480783408) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 10738188320) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 16643981317) (lf 14161207443) (lf 14161207443)) (node (lf 4228325399) (lf 9372062977818008420398) (lf 4228325399) (lf 4228325399)) (node (lf 52232641470487) (lf 82472767504396) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 7674728343549600366652) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 8412679181188222074958) (lf 12819341473) (lf 12819341473)) (node (lf 12986944728738332016672) (lf 990896381156114446) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1035951066443415580) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 124804636852246) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 107762206408726) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797112474236461060) (lf 3539327) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450129) (lf 125359358771296) (lf 1450129) (lf 1450129)) (node (lf 62128917192721) (lf 1044959920737026108) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762097385646) (lf 8560081975002093977638) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838659603) (lf 1116988374025961518) (lf 5838659603) (lf 5838659603)) (node (lf 12416622745) (lf 8486529193584326639668) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068054) (lf 7969786150348663422988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693419987324829752) (lf 107764890763326) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 12013838499) (lf 1144039658738401380) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9372062999808240975958) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7969669061156398088212) (lf 1876195) (lf 1876195)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 15906349197) (lf 113261375242286) (lf 15906349197) (lf 15906349197)) (node (lf 114912724082829) (lf 1022421579755667488) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 8560226083593100328986) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 125351036682245) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8264952088618760306734) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 15235334214) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 127554489745446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972959257) (lf 1116991672560844852) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 9371873833230728282170) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043033) (lf 14765096972) (lf 136903762043033) (lf 136903762043033)) (node (lf 25502253116) (lf 118760409858116) (lf 25502253116) (lf 25502253116))) (node (node (lf 15369412773) (lf 14362001436) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 1022398488668962828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 7010501419716539875348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408175))) (node (node (node (lf 1646727) (lf 3375473) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 136351522422836) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 972867686110003236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925805) (lf 990895282852429856) (lf 925805) (lf 925805))) (node (node (lf 11879456909) (lf 13691314252) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 8412643134799017001006) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728707) (lf 15571116136) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 7010609525898806263864) (lf 1859795) (lf 1859795))) (node (node (lf 1270030489893355530) (lf 1026932874287022156) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12685107381) (lf 8855365009061525962828) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 8560027918612425900046) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 14496284760) (lf 3482023) (lf 3482023))) (node (node (lf 2751782949) (lf 918833285130780700) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1022405085873045518) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 846758100114833428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1008919572671741980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 1044959918052671508) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 91269531746326) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660448272) (lf 123159127523406) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1071971074416656526) (lf 15235153968) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735087) (lf 96768029491236) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (node (lf 4228177943) (lf 7600977391653600460852) (lf 4228177943) (lf 4228177943)) (node (lf 103367511432038939215151126) (lf 990876589812301836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 7969885255928744820796) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089471455658008) (lf 1026943867054456839) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685090993) (lf 9371981930616901648462) (lf 12685090993) (lf 12685090993)) (node (lf 123709890896033) (lf 7674728318260832927758) (lf 123709890896033) (lf 123709890896033)) (lf 3195157))) (node (node (node (lf 303109) (lf 3277145) (lf 303109) (lf 303109)) (node (lf 12684976293) (lf 1080989262411497500) (lf 12684976293) (lf 12684976293)) (node (lf 1695947) (lf 1022418280818081818) (lf 1695947) (lf 1695947)) (node (lf 9150666052579048063176) (lf 14765178902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43433863553039) (lf 95666437472284) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 139653010145376) (lf 16174686353) (lf 16174686353)) (node (lf 114912858317001) (lf 972881979761164350) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992432) (lf 101166210285606) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 8855473082258443518004) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 990895281510252556) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 14765506622) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 1117019159478976519) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8855473106447699329120) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7010456383720266088468) (lf 1876069) (lf 1876069)) (lf 3178785))) (node (node (node (lf 335879) (lf 3408231) (lf 335879) (lf 335879)) (node (lf 1062952877965000844) (lf 126455514972206) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306155323589) (lf 124809335013408) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941731) (lf 14765211674) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 136347495137287) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 7527109347266800336942) (lf 33538930286629) (lf 33538930286629)) (node (lf 8265082710607389065360) (lf 13959454800) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 990896383437815856) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1144013269854748679) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 9371909862027747311674) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 990873291411587086) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884563640382) (lf 114362497499206) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6912532515) (lf 16107044892) (lf 6912532515) (lf 6912532515)) (node (lf 56630151028807) (lf 1022407284762116108) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455)) (lf 3211569))) (node (node (node (lf 1646725) (lf 3482023) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 117660227125306) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784527) (lf 1022418281623388198) (lf 52232238784527) (lf 52232238784527)) (node (lf 893005) (lf 7305793446681575456800) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 14362001413) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 8486466139891008454702) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973254165) (lf 78074720927756) (lf 5973254165) (lf 5973254165)) (node (lf 16712114405) (lf 107764488110136) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 1080977169327194190) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 9371909871923351961676) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 8560036925811680657422) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 15570108510) (lf 3211529) (lf 3211529))) (node (node (lf 3288670245) (lf 1026919677798285340) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1022435872199081998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 1433771) (lf 1144027563506122780) (lf 1433771) (lf 1433771)) (node (lf 14564335817) (lf 1022408384944848918) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 101165136543766) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 136353267253326) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412365) (lf 1022431476971077688) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 103365099356196) (lf 16175194319) (lf 16175194319))) (node (node (lf 83417800140907063963435012) (lf 810743599364210734) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 8412643138097551884340) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 7010483400919983849484) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 114361826410556) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813457) (lf 1035953267547095140) (lf 15100813457) (lf 15100813457)) (node (lf 855787295642878112) (lf 8486511197877514797142) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709823844512) (lf 114358739402766) (lf 123709823844512) (lf 123709823844512)) (lf 3162391))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 11879620749) (lf 1117019159478976540) (lf 11879620749) (lf 11879620749)) (node (lf 1679437) (lf 1022435873004388378) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 7010483408616565243930) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113809185431691) (lf 98965106622492) (lf 113809185431691) (lf 113809185431691)) (node (lf 483379) (lf 139653278580836) (lf 483379) (lf 483379)) (node (lf 123709085573321) (lf 1022431477776384068) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 7674701309857208188966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 927840488210939956) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 9372026952319524274228) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288969) (lf 990899679556829196) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521802424) (lf 891820484667686980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10773348921001831055364) (lf 1144046255673950320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6778593349) (lf 9150621013826612281444) (lf 6778593349) (lf 6778593349)) (node (lf 13134568224772871192612) (lf 6936696429023057936404) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293473))) (node (node (node (lf 598033) (lf 3211625) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 102266661453876) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 15235022880) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 7969741125347505913888) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 11678031918) (lf 3288604689) (lf 3288604689)) (node (lf 11363464596172608782372) (lf 8855274920576303972398) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8855446076609772716176) (lf 124809066037336) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1666396739890462770) (lf 107763951239216) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 14563877013) (lf 14563877013)) (node (lf 846779546229620890) (lf 9371954898024021098554) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1117015867454455960) (lf 6124994650483552600078) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114775790) (lf 127556637229126) (lf 17114775790) (lf 17114775790))) (node (node (lf 127005338443943) (lf 918829986595848220) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 1022421578413490188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 990888684977258516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375413))) (node (node (node (lf 1384601) (lf 3473779) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 131953878499386) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364581849158054887438) (lf 1022431475763118118) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 8560181050895361425440) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 15301640197) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 8486511175887282241582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922480205844) (lf 6936642381429482881036) (lf 186922480205844) (lf 186922480205844)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 1008923970718318599) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 9150611993433217990732) (lf 8523341871) (lf 8523341871)) (node (lf 12913288357932668993614) (lf 8560081961807954444302) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3326217)) (node (node (lf 7046832169) (lf 1008908577555300380) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1022405086275698708) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 936830092662407188) (lf 66528037642343) (lf 66528037642343)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p35092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b32884c62120171a6c3644e3d8e92228e80588a2903721dc40d4d1d9a2634740be8e3c9a2705dc0c18d12a20f19cc4b489310436441615e87f386861dce3b987f28a3b147437a510385a21bd2880c21b06f20d0a87fc03b007e0a7c10f8254a1fb0cc487dc37505f543e633086cca1ef40243fc4fc99f921b7a87ac5b919dd43ce0f78c82a1a3019486880aea1e31a7c26086c6a1df1a743b050ed807600fc364866104a943ae15886c8a1d31a6c2f850e78e32152439d50e58d420a9c36450e38b5e1bdc31585cc90a321dc42840bb808602ea870c7bd0331437e34785da8ef3220c3bc80648f8320940ca87ff0f8142a625990a900c942b603290ad037943763a490db909e222c44d50d982ae0212860c1992182151286bc8330f3f22443cf50d58aa6021285bc161216d21ee44c887b0dbd434e0ca90bfa17e1e8a3cbc8930f2d434685d8776a19f1eec0cd47918fba20fc3c850cd81fa04c2865c15902693ff60c987839ffa1e0a864c3f70935431e2a990c589a602123f4c88b0fd121f6445887d0dbd1f8644c87e0906b220c41a50c38f6e1e264488788a18320d485fc8830f7542f684587f8a177224c3c150b982c642de0798084a16b107c39d50b381ea0212858c377074d42be41384faa15b1f143bb50ab9f221f9a854c77911062082853c3970d9126be4d589af010942960758084a147059404250a18a9214ba84fc2b7056a021284ec29f0d420a2284dc4e9076e0fca822c6ab2089426638d86a30ec1425e1bd88469063222c418509582ca0844849c0f701091fee40087faa1230a6c142508f85360a22846c7eb211721dc42d50158ca640543fc50898a723dba809c37b2025228e45187f3210f1d5c36b8342a10b3ef444a5083a05e19a2840c899108941fe1ec8ccea02f16a480b507d8e121a3c3aa507b81d2031a83cc3d90bb540f621684649ef710740424f799ef20d7c7bd82cd20791eae44887aaa0ef1ef43bdc77b00c93de6333822d045e3de283ac7bb0fdb220c3f647f1907e1fc2839c3870ec941c62f5863ca0df1a243aa506d8d421b32434c8690ca541ae34e875ea09b19f421b904ca0d31c743af50378de60b3416790370ad91db63b68896a0cf128435c47738ee622543a4506584520e041ae506384520e1c355906186b2417e37687669f6705cc21e8fb320bb08bc0b9835ea0b701f404081a08eb71a543ad50598d3a1d9282bc69f1fd9211e38687588ee31dc4423500180ca40041955055821604ea829c6891f55156629c85168aab15540408558a0a31c74299c3830ec514b629986eb0a59413e34b870d06fe1d5a826c69f0cd1412e21c8435006141263a3876f208f1c2434787568bc316a42f05045870e1d82821c2090406173a820c5b10b6a0792432c77310ca194a81fc74f0ca6225445288649f0316bc3738f811fae08242e7503d859e40ee21e9036a07302840b89037887600c281ac433085e00c2819c5f90bb940c642c88a8a05f16cc2da8030a05b1c2c2bc8754a057227440bc877102d40a635b9027912e226443850259efa21ba811c6831fd940863448756a03f39d46fa81831a7940760d981eaa03708a414447f58b5e1a047f6476fa016228a23cc5a90fea1fe43b6876f0f9e215c43482690bc211e432950198fa22166445885890cf219c329501787b21782803c75d200e099a80ac87710d1404e15f8342a023086c15f834aa01f13a42b2500d89d214d2805c8a51129402643b87d2a00f1f4c43b88aaa00b078c35381e6a007013c0f186a71fad40063f7877b90da1dea2f2c3af07e909d602785e504ea0792182c03f040606ac0e842fb85f61b9c1824197828e03fc08f81971fff1e5c7fec8930f713fee27485669ff303640c941078212041c37a4ff7858e0d627fac03d0df204aa7f9c6ed0de614aa7f8c03d02ba02127f3c5eb082e3f9a73fc5af0b660f3273cc2050406094a73bce771cfe0ff473c4e778806102473b4fef8822104c2324fed844619a27f2c21f1fc93f9e0278fe6824704140914feb843e1a0c7f4c4310cd13f9e0f3802f07ed3f9635382869fc7014420b80849fc33a443598e849fbf0e447334fdd820a0bcc0914fdb816a1a0c1294fd987260e7476c47c591261f127ebc203009e06ac0f3427184e23f56027820503d100060068005000201941ed8775101722444054fd38e2a3f42263c4c701093f4635583850ec13f3e19b833901093f3621080849f973f2c3a788950ee61fcc43c83430c9e1b7a7e5c6450c8e1b7c1a18fc990fa222c3fb4fc7820604a27e2c0790aad3f0e356849a9f8313a47c4856d1f7f10ec1fa4fbd914a1fca7ddc2bf0e1a0d2c26dcf930ead135626a807d09b53ee634a8faa9f6f127c21384469f6b0da43a54fb38de615b27d8c667045a08bc31cc6390ad93ebe1f580309f5b088c1b8835c9f571c343aa4fa9858e0c0a7d3c5390b153e962d785cc9f471e8c441878c9f4310c42b54f9f86620bfa7cec41b0e753e6e7be88428e9b1d3432383429f3313a47cbc4370ac93e5621b856c9f27229c7c8c8990fe93e3e15e83429f1b191c3a44f8b883a18fa40ec789112220727c4c4371f0f13a42b648679132219a7c2c6770e913e0e15f83489f030b340f34f7f875e104437b83ce9efb22944514f7b8ad61bcc1af4f798ad618e627784f1006118de31b80830c71) (ReplayFast.packedGroup 6 0x44f63549068a27703d40d051398ee2162a89ac56f0ac940fe10d8369207d44a6109863aa24f0abc1558084a24b042c09a511f8a821c9a88ec7770fba0a5a86fc677209113b6296852b09da04d2868c6f70c7543361e085baa18f14f439350b7842618fa854c7151fb941e607480ca8927197c24950119e0a1c947b74fdf875e0fda433c86710ad3f76354875e9fb71da43b54fc18a761c9a23cc69908f13eee02490a89f3b00cc8684f81809644d214ec29d2239344e2d78f9c8873007421c48a589a2431a0cbc177032d226601d8fda8b9b16bc2e648938e1e41e2448c0511f81222e1bd8fba911316a489348838dd64492440c1851a2521fe02290cc90f316a486f48778cfa44a243ac67d223d21b610890b690d7013c7c0486986f24042430c15d1fb921561c98fde8bbf16a42ef45bb8b4e16ea08fc035023d176e2d485da837f00dc0df41c1806e07020dec03703790f0e01c83c2815b00cc05640a9806602a2055c033015502be01980ae8263011409840b9808602e205ec0430179076e02381da87bb01241ee43df80920f7a1edc04907b50f8602483e08bbb16a42ee484d913221323bec8a50ef921264528854905f2294417401390da004a3e3c86d0f8d1e1e43687868fb721b43ed478f90da1e3a411c86d1045203e436880e901b220c43048079106201a3d1c8830f451e6644187989003220c40647e590021f923dac8010f6920b6424882c9033212440c47b390921eca431c87710d1213e43b88749083222c44447e391161f8a414c88b105120fe445884e8fff1ffc42048258ffe2092408c7ff102120e641f88628fbb20fc3ee47c9907e1f22402c89310091ff644987fc843b224410e476991221da23e6c89110711f2e44887ca8dbf220436f477f90fe1b7a3bec8790dbd194e4358652843b1f3410e40658efe01923bbc77d00c91dd63bb80648ed71dd403240138ed6004a819c6870b5240ca2dec5a70b7916fe2d385be9f7f01447df448380a2120a889c04b222538162d98e04a1970134865507b809641ea874c5b121d1371625d8dc4923f19ec48f509b80a2426a84ec21f213941ce3559072a03b013c80e4275840a09d2801c203200540160279004a08716bc82145e580a2179282ac04d20a940b634a902c9fcf08247f34123807a048a0f1c04f03c5079602781e483cf013c0f341eb809e07aa1fbc05107ed0fd602883f487e701441f943f980a20fe20f4c04f03d102d601d80b4836b16d40da43b98b660ee2094c03d0251049601e81248193012c06440cd809603322fac5b10be93f1e01e8fc6826f013409b413b809a04ea09cc04d0271032e02580ca818b012c06240c78096031a093c03d024d04d60268134825700f409545cf8b5e173a2e9c5af0ba517ce2d885f28be316c42f845ef8b6217ba0e8c03f03a10f3602083cc879701041e543d180820f421e7c041079d0f4e02083d28ba316bc2e845d58b5e1752891c04b2245258601f8960a1c719e487150ff8cfa43fa820c04f208139fe0208e7e9eff01047bf5137886e19a23b4c769002542a607183ff215144d6062809b013a19a2899ceed1dce1c9476943b787ee16cc1db86f4a2631994117822d0dea44be27584ed006144ae7398f1f0b123c8a893c68f0bb9448e07584852225447610f80eb01e20a1c7eb82548907120c7df511b8dc61ba439d5113813a031a883c04b009e0a1a86ac6f70c561cea3a2c745219301442964f9d8b6a19940e882549b27364c1308ec28b9b1bdc7ce85cca103390c0bc8d309c7b1c6429786e50e7d10e6014843921911d1638c852d0a5e0edc1fa47438e861b843a24e05882a106c1dc4dff8aa2435268bc1770306345a6fdc15902ae1cfa6e2c69f085a125a6e1ce050306352a6accdc51aaa11d46e1496180da00840e849479bfe356423a8dfa923f1a7c25d86cc898b1a7c26286cc80cf43fc01e803f21fa019a3e9c5a90d261c448974067a2460104871912b0fa64474033891f128e24dc4aa867310b7086c42d40678fa644ac033485b86fa449a033d11d2246010487180671252257c4d582b121da0df434b91090bee3e3c4cf87f90b521c2443b885b225d019e88e91230076019c00c803f00ea19cc0f1911312c2248c498892b056209541bd868f043238f24b0d12312c20de41bf896892c3019c03a801903c6444c891803b007e25824a5c591112f420444b47d3a24644ac02090e300ce006403a837703c6444c883891f128e24dc4a585a70ce6086c15f834303b21c4434987f908f221dc3e9893ea20f44ac88347d38fa6216c34f826722361772883c06700ea00640f1911306ee448c02090e3220e24a44af899f1f1e0ac42d481d90e221a4c3fc90ed10ee17dc42d85dca20f0aec1bb9123007600fc339910712460ac412a82190fe5441e03380750032078c8898377224600ec01f912d12c3441c158825504321a5c3398e3d12c144be0ec85dc92c341244b0512d8e2a41aa895c03b007e0d8c894c2b104b5449e34b8e3ca24b1b9428f873ea20f010487191071355448e01f803b223d44863398748a22716c4889511f8562088c12a511d8e2a43ba88dc5f7051e1b2288cce9f1be60b6c778511782fa30d288ac69f098212627c7c21b1f1d444e310871721d108ce1198668a223074c1478266a21f3734886cd2702fa3902885c69f0982)) (q (ReplayFast.packedGroup 6 0x96c12b81c5044a00c2986c3690ea14c2e2fc85baa6131bac3a053078cde1d1a982c3670e913e6e7cd8754a60740943aa530189d21bd28f5c68123d54bfe97c90caa5fb18d40338084a5f7135426f80eb09354be6086810f24b14bde07a85990341496639a87310de904ce01580250266496297ac10725bd4bce16d81bca5e3055c39b873325df04dc976c10f021a1bd2975c09101ca02d493d80c525d310b43569216a5cf20443c952e5844e07843538284a5c705d48f180c4a51b056494651fb8caa197c234446f8c7647ec320446788de196423352e188c6114c33447c181c21f0425852df82b60492140c281242d076e2ec81daa5bb1a042e752db82ae081c19d45c1806603743b544578b82115c1e652d982c2039c7bd52d7830602ba96ac6c10d7a19a2969c739084618f42ea92d18e724ac4967c6790c794b362c986cc8f531bec2ea449990221ea2249c49309314b2e2c48f6ea59318fc03f855ca58f3b8c23d8d80a58b03dc26f52c380f21572960c45d09bd4afe07884dca57b105c1fc52bb8caa197c23552178d06485a95cc1630ab94ade3598f76a56b020c03d84dca56717e41e152b18e7218fa957c10b21954ab692681250abe1be408350298cde40a2955ceeb0b0e3b92954c4030ef14a9e32c866704a54a96227845f0cd14a8e10a84230e721902950c02301094a7e845877ea53b171c1e7529b82221bd294cc1af03a14a5e2c98556a52b17140e852938406078a948c5c70c814a3e08f800b01514a362918136a517140c2ab5289820a0492943c73906754a1604980b48f971f2c3e15283875e3f7c30e83cea503022405d80ab24ff42ec3c5523b823e48ec098527d820205bc09887a30f591e0604580a902de1eac3c0527b8122039406350879efa3ef484352798da61b6c7c9c7571f260d0a93bc09524eb03c405a527384160742814d0290e8d49c60a0926302021e343d181309ef701047bd526f8b8e0f4a936c4e90a5d3f2632187569f1f3f247c7526b8efa2212934c2bf1f95499e86d85baa4cb03540698e62a4c7023c05d526181c2035c6b4525f806a00e401b8dd0a4bb102c66a525ba2ea1d2a92cd12f0a5d495e3849047206221e292ac6ed0de614ba7efc4111fbd494e42088a8a4a306940de524f89c6289a926c15f0255492e111835ca493058c2ab807d0341491e167835ea48b1dbc3a552438a720474920c4e309f548fe0aa8138a47b14dc28040cb81ce032a91dc7970f4148e63f182e0a46f0474170523583f61dea919c35b06ba1bb4918c6610ec148be33a9214a45b14e42a08baaa457042c09b52298cc20d82803c697200d489e352871f07e217ba912c2bb10f9488e2d3887ca4430d9c7c7521f86e246c290ec70310f9486e07981a0a433087c1445217843e19a290ac3c10b7d484e0e78302a2630b1c8988ff6a4231db43a7520f86a21bd2906d04b0cd11fb63ec87ed0655482e33b9208a2ab1bec8aa52098e8e1dbc3ac520784b211842ea51f38a9247ca8e3c7630eca1bb48e352058e3e1bd28d2c6a52349480e33f86fb1f4948060ec8318a3ff1c543b151fd812200c28fdc7170be9463637b918ca3f31a5c58451f78e2e47b28f1c38123c547d61c0829b074947ce38c91eca3e31c548f651d7857e475a8f7c53b09f147b637c83310e7d47ae0e785cea3d340c43e9508d8e2207643e9908d0631479e2d4871110f94796163835a845f08bc1ae51e3845246828f0c36b0e95477e3228746a3bb1df444a5077a0ee064a8edc7790f1947660ec8ec28ab3138c2ac51d785762c4a7cfc6f91f3d47563338256a3a70afc1a251d182b204e28e7c0ed08d147361b583691625472e10381e8a39301ec03f81a0a38f19841ac508382e605c41ab9082a38b19243aa51c380f2137a8e0c2c705fd092e1258668a37f055409a51bd839e46ee34085d4a3730e0c8d351b78cfe0f3a8dac6ad0cd146ce27184f8a363088c1ac51af858e1bd216ac829108221f427d82d50e5546b645391ab8eda1d1a8d4c6730e8d026e04d80cca34f088c8d05135886244d28d2c3f10921468e3858539108616328d0c36f1fed467e1d983caa33b1c6c351875ea2c30e048b0519b86621cf2422c8011041210e42288430eda3df4417c7470c861d52415c3c10cea138c27c882b104e214441785bb0a2a46662fb83d50bdd465e2fb91958a6e1c9a8c9c76f0e91464608e836b09fe1d3c8c7c82d113d463638b861d0e761cf429b83370a2a0f542f785f30caa40140d585cea3170ebc1f95139a28a127c89c889ea3131d248428344a30f082432051858aa2189c39d51838412078a8c0c36b0e9d45fe892856ca2fb105420b873aa2f7224c3939179909222122e6c62f0b990f2633f83c91f4945de04c80c4a2eb1db4443503f884e40fa8b9c10b22e3055c09a516f8986168a8b6c19f1f9d45ae10a863aa2d317ec394516785120a2c11381e6a2cb1f743bb516382ba049a8b0c22906b1457e168802702e9457604c80cca2b73a4474387251cd545663bb87dd0529455e2fd90cd8cea43328aac1cf05f940468088f76a2a71e7c3b550d18e3201fc2a7874321a21cfa8a8c09920f5453e04c80c6a29b1c543af42a5854a0a84042514b870a45263558764a28f13e44168852a28b19dc3a351438e3a3f4289fc21b227d450629d8f6ea27f0da43a79085068d) (q (ReplayFast.packedGroup 6 0x3845f153f18ef21dd43c2928f8f2e4a3a9f7c46107a14f8e9f18bdd030630229f1c18527c54fb600e806901694fae1798bb6a7d333542c48ce0a7cf024406453e59cf2079a9f1c187179d21ce43986b699274f8c64981f119054f8e0ff81f518e9337e66f8cd10b0a334a66fc5890b0e337a9f0c165082a157a9efc7a502614f76362916a948733bc2d785b114852c7e58f811d14314f6e0ad812a8b97141c2e553c7820a04a2521ca43278e4f662ff860714692cf62fc8b3ca7af2cc42fd8b36a7ab1e2405c4bb78b5e16d48384bb397662ec43038bb6976717ec2ff8bb2a7a7009405a4c518b7231429e8c14102614f3e0248045184d4f3606f911ca7971ba4377852ea79333bc672872519494f1e2d785b1278b28f42fd8a36a78716c42da81e6a78316bc2da820f03a14efe1078254a77b330c27b8ce485670acc36653bb8b5e16cc1e74d1380e201ec07880f71a254ee685d80a8916f22dc45c8084a76f339466c858918bd4ed622a93b388320f329d8c2ad042a1b229d7c311183935c601e8d70948716bc2d88a399472290c2fc8a3ea75b10641e753ab82ba04aa9d4c41901e2116426f4c138b5e16c4037806d0c752f9e5f3818318254b0607892c0a74f1de430b539fa2ca0a4a96dc305050947ae07884d6a16b1ba43718421216945f637486e322f943062bc8a96a0e308340e84ccb9152411a617cccb19be142c6174d71820a024c81749a78b5e16c44cdc08100fe18ea4cbcbed0306306a4c6c4210d8a254607b84dc92931a2438087568bdb1bec8f54007808a001c6b145cb8816160c23983db108a12c2294c6550cb60a22293c30505f31a047d242e582b2148c02cc4150ab5001e00380491b3a01642918da305ca0be46ae85271b363dfc1d783e90df6170c2948da88a4f0be46ae80491b3a016429184f71b450be617280491b3a01642918da3000e011c6bc8fc705f20bd437c86fb1ae236141f48d9b0a4e36a410490708a4f1c942dc89a687d30ebc1e742e58092367402c85231b46369c00380471af2020c1f48417082610447eb81e71b52367c6cd8d710056160c2dc84f71aba3f1c96f86fb0b46265a02cc0491b3a01646d182e50102104409b8d9b020613dc6ae42e580b2368c0248d9d008e35e47f38da905ca04dc0aa815302ae35746c287430e4a263427b85391b3636944cd83af079611542d142e5800e00b40818d5d0a4e14a437d83cf05c914a600380471af24b6c6c2872512a213dc16d8d9b1ae2172c1e74527809236747bf82e589ee366a02cc0491b3a011c6bc8fe71b52001c0ac8415026e156c08186f91efe1cdc37b8d5d1b3636141828d7105b616e44a44007808e35e40248d9d17f2001c0ac8523082a04dc01692ed0bda0fda003cbf9009236740038d6d02aa0164003923f1ad901662948057a5da04d202ac437092d001e0238d79009236745fc80570a4e14a437a92ed0366001c0f3807f0269001e0248d9d17f214a429386f50a06368c9cf80471af2001c02980550bd64e846d480590e4a361496d82d305ca0ba46c68d5d03320614406c7b90f2e047a02cc05300aa016486040579b46011c6bc80491b3a4e9c2eb85eb0bda4e8402b8da88c2f1eec0cc405797f24bb49cf80471af201246ce805300aa016402b93a91b0a1c9409b808102a635740cc84f70f76366c40683af0c2e16dc1e753a982ae4b6c09b82cb021e1bd29d3cda3008e35e40248d9d1fbe366c9d38fd71fce35c42e98da90b72260c29d89a6a74f3f9c9d381570e854e9e09b8fe700561d0c9d2c20703cd4e8e0818153026d4e862f585ed0e754e7e2c28da6a73b0b341168358a73717d48c185eea73317541078fa4a72f19fc1e385d4a72b1a0c12c539382e608ba9c8c15f02454d3e38a934ea71f03d407b83a4a39f03bc07b84689f3703d48e7458d8a821c047cd858ca71b039c8bb538b949e15dc5295389886215bc2b450378de640da9c3c38320b14e16367839d0e854e0e7e780850c6a1d0a998c3c126614dd62a4871926ea134c2688fcf0e7e1d0c3728621090614aa9bac65f0cb2168c36686c7033a4dd29c0c70d0ead4dfe21684bb23494df62188564a2631c7c898537b856244229bcc78f0f5d4dde34e934ea6eb18cc84f5373a3261d52368d09f0d9f1b4432a86cea6e319ec26586c6912716a4449536f82aa04da9b6c74726d745d4393536985761c4c3be53678e3a1d8a9b2c02b03c54d8e1ea849d092145ee34585a90bfe45ea9b0c15702714d7e4248894a6bb227442786b4a6b70e0c8ff50378ada10f481b535989d214aa9abc1c526314d561f8871f0a55433e3bc90cea6a71a0412b53518c0e1c9a9a7c3830ec14d360b4934b88623e1a9a4c43709214d1e06d8293015242ec3eb53458e4e45e42ed53438fc2221a9a0c7570c9a0d0a99fc7e3108221f417084f589ea1caa99ec72910e72104439533b8e3e17ba99cc61b0d361b1a99bc69d20d14cd639284f88eff218c3bf5253a4a61d5a999c8870e514cc62dd84451032214a997c41d07a54cb615d877ca657127c26a8f66a6531a2433884ab0d694c9e2fb828f0d6d4c961298259055e02d281ec4b920794c8e21d83cca643083c31d531f8dd644d298ec6ed05f94c661639318a63705c498ccfa905fa05740925317839e1a041295315909a21c2989c6070b754c467be8756a61f) (ReplayFast.packedGroup 6 0x4b0e10892c2a93f035ca4f4a0181ae2802a15c0d7285550be208942ea8430514a1054b5887652d2928c1ef24a14ec633e93b0a503034494052f782b64bda96cc21525b1076e0fa81daa5e707e497952d188464b42958c21525614a0e20e9282a30b1c5c8c251f586e247d28b4c70322d1547e20d855aa90f083ca4354f9841e53e222bc42108ad538e20b94e2a52b083c94a544f82c6513a173c20d05cd4a461079290a50f0854943542d883a50b2a41c209290550ce20d94329a27195c68953138cda4c4aa07c657281d224e3488892a67319e499c526581ae4992930c0e324c12226384888890ff04fc43f48798e1221e2430c03d10c10a5606a829527aa1f52a8ec15b2511001e021800687d310441f453e781ca4f9a8dec41b2775462e37d91bca02710448c544838826120a801c1ab2005179620885e489b70dec26d9012aa3746b49c054df8596537a90bd1932701114690b845104a954663fd88a10e95545ea3785eeaa2b186c99c84551f49544e111837120c30e0c83055118c86191c7c9550f8846157aa86c431201d428e10890a299f3057467c550b8816038c3b55509883e156aa83d09f0c7d521e20e948699f333e4a2055058d5a45daa81c1f50b7254060d281bea9ff1bdc2e754fd8cb2125aa7dc6ad092949be20e926ea9f3171c0e852a18996134c95083caa9ef160c23b84b0a9eb19f436554f381d245daa78c0d1011211dc2c3942b103b207425854ef8cc2199c24d54e1931a0fc4a7054ed81e2117494254eb8caa198412947db8fb61ef2a74c7190a693f361098fcca9cf028404f8668a9cb03d426f54e38bc6121c1fa54e18d8a42daa4bc0f1292d537e1648030a52706ac94954dd875e5062a6dc0eb09ad536631c94d782e200c2859c155216542ae15f831b21560d0aa6ac26f01d23e02a69c4270889534681386b8a99f4604a66c2bb23b9532e37286eb0e7d220e2968719110614aaa64c41307e9531e355875f0dd219a230bc0d30c2d4b0e106839904a10a2e03e92c285070a2c3308282a98b229c7c891d2a9870b1c1b78f9ea98318843a154bf8d061192a5ec4f10ac952ee8db846aa973227442885bea61719b498554b781ce453aa5ac029005a13bc0ba856a9ec31c3c29d917a9b4336847b084751eb152ce34d85eea9631bac372873aa8af10141d6847328ad207ea1f8473103d52be3bd88370a8952b607090cea537044c94d54ab811203440554239847219a2008c011037d52a61d69464a94f11cca3254a588121dea952d2a50169528e01c84050ef5528620a8084a93f023c500543b82f200cc0708141287552763998737020d526e02490cea93310fc258549788b202d28edd1db24c552563de8194a7f703c49fd549382ee0652a48c4210d021b04320548f8b2a52360b1855e84b7108ca44425184a2196c12d548b89320f7aa44c1632849521e2e3863ca90b060c947c19b251e1ee2943c165250d520e2f581e6901b20340ca5481a17e0662a3fc17d28cd51f620e83cea8f7105c1fb547985f20742a3bc0ed28eb118405a547382ca1ce4211855aa8e303b405a4fff823e3ffc0c9546f875e10441e5546d88b2135aa35c41b0aad51a606e84430155519e04580aaa89b1c74878481f9042207c40090bb289a51961ff83daa1a705048698130a8c7085404254618112034405d545f8c56517633c86c8a8b710541f954598122039405a54578a220f6aa2ac20f1fc5514e7d192629237246c48b8084a8a31aa43b2544f883e16642ae544d801a02aaa25c09311315126082941aa55301249545447802e007c0425445835e0b42a21c015003a02127facff5024951060838124a87f0ffc23984b0a51f42ec947543d80f201f42af543b808a41daa1cc87b10ae1782a1bc00b015550d60938ff59fea041aa19c461079550c638c871707ed0b9e17381d085d3049c17482f50de950be1d78fdf07e61a942f84095812a025c334542d8b8e0f32a15c47701754a7620e929ca8531eec0c94a0188ea02ea4fbca0106ce27da159c67d0565509e0ac922aa84b00ec0768084890b12142458668a8471ebc3c380aaa1e31aa43b3448d8cf243c213cc48d091e19a2137c26f04f219a2a10c50b02614a4620e92908b8b1714182541f80fa01ec1e7941d805e0742a0dc15f02493f1603e8fc48007203c3bd800307b54e9e06f93a69f9b03dc7e65419883211541e55417811e02e267cc2f5275522064408cf902f633faa03d407030e05ec5e9484d909a215a96bc0d925ad33ae670858519d5505604c902ea4e3034c938540f8cca503aa09cc0118ca326416e8c06a823034c5fa540f84b24ffc12b540d8886037405753f985b2052408f50f38bf22e0a660c5af0b622cce5978b330bfe2cc265fccbf1982101466a4c71a7f243cc638400f801e06f2928c2dd24a1502e0a78147181d502607280910189501e61c817917b9501664c818717b5500e01f803b04b1302633286f10b5e16d4371825704a635c460447ef8ef61c943f7832aa803022c05453ff8b5e16d493953fd82be157a633c0e301aa2fd2604c2ff03a12cf60a9810302492ce659e8b389803319c60482d71801319e16c82db18cd172e1d685caa7f7117405a53f983f607d46304c69807200dc6344cbf881a102465f53f7834a42b29fad3f5030a05ec5fe53f5981205dc61c53f381b2)))) (q (q (ReplayFast.packedGroup 6 0x3df47de9340aca317ec4445197a44e465c9aa564f8cfa095ab26c68f0bc1592e1be9628aaef0dacabb56498c0e2ec28ccc747233219bc5ae51998e8e1d2c337836914611456382853b09c620c4420851523323f02b23c66d10c55916ab195ad173d590e07380c6ac833824533811d13a158fe05a8250ac7b403c32f9068ac773c8c79687251de1545e33a9516ac73197c7c342eb85d61bd2b1bc5711f3158d601f803d0605545e18e83c1107e20a490a90cd036e1c9417d81170a011f0eae1889a858b1a6c30d95171f490b0e16282c30ed21f0c0de532fa65e0f4c20c86c6ac6738247b684f71ea158c634286890d1e19a42d88ac0ac5f07642f0562d8d2a1d5ab15c69f09761b2ab14c6970ead589eafc85eca18343045514aed8d2e2bb2b12c6890cde4c12988d3111129588e8d48a2cac431a847f5561f8fee22a49a052798c9e49e2576c69515d958767918f1309ee37cab0dc08901a202b2a97c6a12a5d586620d855eac2f105c29656158a5e14b427583f4ac2708acaaf561182e605c4817482da9ce20b2b07ce8d1c12060c6a755ed897657b2b06c4f102e9582e1a98668ac1312ec216846896f31d1c8d4867716f1581e8d48b58ac0b454c0984d1183123442acdd50f0846566a996c707265949ae382926b1f81580e20d83d2ac03010401f85d4abef0eecafb55ff836e0b8aac9c4e32b2520360bb880cabfb15bcafdc43108d557e62fb8fc0abef20a427c5335a19a0f0499a521d8b524872afac53b2be73f04aedd5db09f157c63a587e58fca2282af7c61b0bd957b6216869f0cf612446e283e908d202c405980c4abd7198c37a55cf857e573a81dc2c9207557a6a6f86f4abcf138ca9555cf89c6573aae9d5d3152557962a4871924d94c9e04084d883c3078499355518b720f0a83dc22906c20d7416682cf2aa2197c21e843b20f6013c01853098dca4c22af1c5ed16c957861e094d2abbf04744aa55dd8d5a125aaedc5f707763e92aecc1b704a9575e38b85eeabab1b9c3768740aba719fca7f55d1884e218a81fc6770d3240faae7c7131f954c4e39384f3262557360bb84faab97013c02885f4ab93199c12a557f8d0e55fa934c70724d1571eae1889b0e95570e38395c2ab8b284ca948a26ab870aec99f55c18df646baadfc6870bfe1c0c2ee55bd90a2568aaddc71d26b156e634085d0ab6f00e4019844aab6b430c0ca55b38cfe3e92ad8c0ff023d203607f8147101956be01a803909fd56b62ff87030e5154ae2d4952aab57041c09455a9886e15a2881c02d005e440aad3c4a129a520b694d81748dbf20b436f55a58b521a4443151ef89c647baaccc68b2b3144de3569136ab470f0498955a182d215a2acfc821287d567635684909f831c147e0559b80fe1902accc4a10d694c5634586070cda0f042509313262a1ad2992c1cf2b1200a49925557843e5564aab900304a554ae387887ca033099c80c85dc90e719b430388732a55565e2fb85ecab2b1a8c38d85f0ab2714ec27d44518d521142ac8c41b079555f632c866704b11146216957c8763087c1d88683043e16bc8c581cf08a10ec62d7868123160ec4ac4558f807e00ec128558d83a617c2ac5c029005a05d2ac4d18b0bda489620e83caa4271bec9094fe98cf63fa2737c707244934de6f68d37030639baac3c1891cdd3eee2398fbaab0b0574944558384460b1c1b9835ea0cf1a2c833558183b245e2abfc5ff0d6d55f625c84969f633ec481b835eaaf7156c2ce55798dd615b2abbc11d1bd955d604a80b4aae74c940498258aae34c5435b43b1876219a2ab7c3b107a155b620d83ceaad71c5c2f8556987620f2aab3c065104a12c2ab2c5cf0ba610441d7867f0795558e382853b0e5555860af8126aabf01441f78030aabb081c0f24f598cbe15b277ec3d91eb121be424886e9df30a1414186ad229d387677e8e1d0a223be2aadc5ff1781556612b94590505555e12b9459243155569cd865f0771554ea378fa5082e5532aa8c6f306a215aa83dc28520f60a32aa7cff3219614d2aa6d3990c7e3e92821d04303c945e638186870bfe17748bc8728aa97173c7c585d4aa933ec481b8360aa8f0ac4aa2c67d0d991fae10d82bf03b20c6413390090fd5444634d86cb222243a298ec6e12639055e0ab8136a64f1a9c14293270be14d869b0813902a60bfaaa1c4310cf6420a2dec6730b7940ee37982cb207615b2aa0c437210554fe21e8030aa7b13bc21d8564aa771a0c23650238862408a263c4cd098d54e634f8496aa6f19f41118252aa6b085432055338e2a1d82a98c5fb0fa554be10f867d0cd154b620b83f2aa57181ca9250578cfa10dc82b552989d244d2939c683272a49cc12b55278caa1b843b0533da67a1ada110c02704424c92982d1930ead431626890c4a1431c5485047afa60a4214910401380261ebc0b7552586461c1c39455078426541aa1cc5a928714bf631992fcaa3719bca8d52178cde485a903c67f240d4a8602092a0903f037440f42e982ba0ba2604c6571811000e0248002a2f71c3c8bd52f18b624bc21dbc051076d136e38684daaa2b19fca8a552380f24a22a7bc40b29ed538620994e0a1a7040486953738e024dcaa49c141292504ce0398132a5a7085496952c988464b2293cc64924f1434604090d0832f00d40cb55218d124e02859c04d2165) (ReplayFast.packedGroup 6 0x2196271887c909b136c383837714f2274415f83690ce6204e982864d0fe51e06a98884d22ad1dfe21b95791fb9194e33e86c88947086c15f85a7078219d43bf88650ca6139c40987fb29a6112443484a30f0147d634d966ca3bb338c8ee51798b4e1dfa847d6870c8a19249888746a0cb05a44344e6f8cde1d1c595889d11362144420931296531a2490b4aff8d461c6cac644f586ce49e226dc4db06e213d2567c6ab211d28be191917889eb13d426d921f0dda43bc37982b90dce469c84c90450ece197c2b285711566088c3378747113a226c84587e3108228bc5678aff240e06dcb448b2906460dac16f4aff8e0e41941918e6e959f2b3c57f85a92b8528be4e289f5254e28ba832d5ad2c921ca2737cb292a622c9a65dc2c726352cb6197832d213e021426786cc9657169c8ee91a890d70c8c15d836b246d1f0e1f583b889eb587c596886b09ea15c479b8ce706fe271456795c31136478227ac4db06e21f0c33f843110d6587c596870709b6419409491f5044658c4b22875719762cac6fa88a90646210427a8e6ea3eb19fc26d82230562095cb1f83a4a0cb0b3c0b8835a90d7587c26d886b0ae23eb49e3964090d7136c3e183710b5e10c4114867f0cd21a9c832916110d60a6c8fa828301ce3be2939c2bb06d6047491c91808f87587c59692730f8559161bf8a52a4e7136c1b892729657546c595527389b641949e392730ae25902939c4db273a08a414d927323ea58fe1d080b32c5305840d056238e0e22547be95cd14a52cb65198b2d2be70c8c15d91e1023a0dac91cd23911351f0e38387c2ab870c8c1b595c28f871f0cae688a70eda588c8f091a9164d1f0e4e28afd159e57cc2d3832306d61f0ab0fd1a709b557ce8d48afcab9b0dfcb1453b18a7657ca999c29b2cb54a9e1919580a40b13a4902527986460dec15f87012c3e49e4ae14f8ba31656242f681cf1f1600a403d82132c7d4806b398948a3b30834a7593b0a33307643fb87e90631332e454875c996f00ac0ba4ba18d3616c47f54b4b8bfe1c1c42c88412b7e0c343944b2189d25a447c444db89b629e45a58b2117412ed6ae68f8297432a8c5d0889b2d0a42645584ba19f6a27425a5cb2106f62d2c5d14b9f8cf2186c8724b4b86f62d2c7da8a329697138c1bd82bf0e0e226c420887d2ac63f042d383230bee2ed42f68b2c96434d9c590474d913a226c84588410e992c861bd8ab695db0a74953413ba5da04ea4bfc5b10d4e3faa4bed1450ede40b23a6d5ad061a56fa0f0c22703c1136e5a584db26ce0afc38387230aaa426465b8f3512fa14ec8ec867d05620dd434e83630d922c843a685f706464cca26dcb4b12fe1c8c2aa8f35199614ec26d8ba32a362e824bfc97f16951d367c8876d0e9925fe65e82bf0e0e2e7c519897f15da0ac451790471152229c3f48f910eda45143a68a0d06c658841d089e5063a48025cfc3691f6a3cdc44a85711f7a10c48d5834492ff28cca8d8a3092fb0afc8cc82bf0e0e0da47da95cf24d2227444d889512fe25f45d08b9f09ce1394845884f10823ef433785ff0d0e56fc35b86b52c8a1c9c1a281d503ae0c9c0b587692a1546665108a31145e17fc9354f33857e466444a8fbd068a21a41b489e499973ccc15f870719960da4ae7951120922e7a665c7230aaa288451796931995594e0b495ef9f0e3fec2188570a6ff0da4b298fb4a68305a47fd51ab82d23e1a26dcb5109b63cce5198ba3171b0da4ae744db8e0e1c8c5a885550b6246ac2b88f3309b614ec34b869515ea5a645c651ab857e1c1c5a885b109b6588432486972d0e138c57a4b518d3616c438382bf15da28cc1b48fb5112a3ef41a18345043205a47f485711ff52bb615f8aed0ae23e6426d86430d2a1d1c50b889506d24d0226dc75709b6229c32391aa95db1a6c2d88fe90432136c9bf962115d9136e3ab84db114e0d9c1b4876d13ea57bcb114b4b96962d6cb4f8b5f26ce2d42b4fc9ff2a36411c8248f3716ba229c33985710eda2d648f0874b16220d8c8c581cf08c221da5a5c70713fe42645af951b16a23cdc5ae85712c0e22547be87570d2a4dfc5a55607a3c2581caf78b10ad3b4394141820922cd5a6e2ff84a126b959b633c966ca54f108426b51d985620e843918555197a3cd4953853b15ea472c8ec8b9eaa371a24a8d566b843659aab4cc4372a5d4a9e350952f043e4a9cb4bcfd70509596e10f9316996f1c8c2aa85a9196e14ec5cf4b518e461554b2d8b50a627181c9895695ab2e1f4ab49c4e30a7632dc43e56918e3e0fc49aa968fa55e14d2b46c64d06955a2e10481e8ad130764adf568790f621f4453889b1f915a1642095e7060e558ab41c5ff0bb55a06380906eacff0ac448f526b89c649aab3ec5b10c6e33baafac4e32be959ee0499470acf30af417155f38efa209c44295f2acef05a42b6506d854e41b27c9c37d0d2e086c7c95675a9ce05d2857c4e30a761df485756738c0e169c38088ab11522144420931310f959c63338288a42b19d490a90cd036e17dca7586c8acdf1edc0cc566d8c361b22b35c699084e2192b34c2b10749599e1009076accb198412b5663823a5972b30c6791f49597e33e8254acbb226c41484fa9f933f243a3565b8a763cd2b2cd55f2caf0f1c1dc553faa7a54fc2b2565593a229e4533836923c20af4b29c8952683)) (q (ReplayFast.packedGroup 6 0x2dce21f85711f322dcc9958b9aa41317ec9044b81aba2128cb118b812cb22c8433883691f6a227444a88171036213c7de8fc9154211fc52e5659ac462e0433895d109460da4b2c867102d23e245508ac51f6a1a2cb4d565989461d3456251a589d210dc7cc93550b2646923a6c2bf1f6a1d348c45631ac622afa23fc68b08fd58c638382bf1cdd2e06b1195292ba2128c38382bf1f6a39bc44d8b810fc6210445b888b1635588e2518ac8ac3f127ca694b739f3213547b384a709562dcaaedc6fb05924812ae8c4a313b54e6e03c84d891171a041ba888aa10b42147e453438e0e0c8c45b93430e554c9634584a70d694c6e34386b4a4b70de456a523b811e49f2904d175223d3fce8d4935f2a61015e38e86f50a6a3fcc0ac8056a2031c1c191836720cf496c3954fc9857e44027c5c747228a19bc5c449df8efa221c41395db223d233607e923a8687086c1a148cb8ce2419a445c723039e17b48c593251f1608842fb946f0cc2087c394939b063a4c721e6c3af0799190e34486b48947232c1b38369094623341bd8707057e4c6c445961f2c46482432186772c5a1d5c2f69333115617dc30d89df21163f22904d2092ba215dc21b89ccac5b19dc3398a0eac4727bc33b92092ba215dc21b89f0ac3f284c33b92092ba215dc21b8a1c91170afc1bd8707211e138421895d10c86191cb3b888aaba3423c2708747112a15b47be8fbd2ba13f263e98a10910b221c442876d1efa3f22ae8c75702d25a32906c69f24194c6e1bd951a93cf277c4f389e12636419aae6c6772ba1128e466833d0945555e158867d2215544632f846c96d7129c2558b6aa6ff15dc2c5533b8aee1d6a968c0df20ed4a9e34a85770b1949de10a92d0a4eb19f415886670cbe10f412b92752a8d480633e82b104a253ac900524f843e094a900c25324ee551a8ecc6ad243145fe29e858a96f3132cb0f49f38cfa4392466c36311971c1c40948b98d2a15e43ae48b7857e4a9a409c2bf06f6544440944f59be637340bd81871b764a1468644a38e0e0ec415f837b09ea4dfc25188b713e6138c84748b7857e0dec383937f0ea622dc0ce88b9056219f4abc910b07123ce44e788bd8af2273245cc70706f60afc9bf89d72402252445c88a8916f0afc1bd870726fe22dc38382b107520cbc196963109a2134cac7908f010a138c46648b7857e0dec383937f116d22e6420933a916f546c927908e89470afc1bd870726fe13d43a984a3033a067c5bc82b1116e22fc45e957922fe4764ac648b7833e0674a9487532c460cb41c98fd92b1e19f4aab917f0096013c6c988b8894754a415f837b0e0e4dfc27a8b790562128c4f791450cfa22548858f7d2c5a27c2251c2bf06f61c1c9bf872307520cbc196958f2af219f4ae6910b09a2134c95090c5116e462c46488cb0d2e234421384a296f30afc1bd870726fe2de434489d6ac47588cac65655843e0a1ab29d00f2c83196432f86c8ac7f5164143563980f601e419d56318d9e589ea3985a2ac470674abc561f8cf641b2120c59f2a121682118c231048219a28bfc4e9218a021436795470a8e105c32f917f0a59581e21e80b4abf3060469355cd8cfa1b3caa385a30cc21a6c2a393250c7957161c483a4aaf3087cac7867d0d4241b48728253220e55e2ac6c3890741542e35b86b52a161c9aabcc20f2189550e26586cea7ab0ac41d453538b524a7c3e9533b939e589c4e9531b851e4c5a5bcc2bf06f6140c3838b790eae0da4453876d228a546cae253138d121a5454e531194ea489c53e42c18b5a0b043be50af8de606d27c9d12f206a59640184f338dca44d25d8c22326a52e8e38f852e88ff109c25090670d6a111c0ff85f7014e02944cc829307aa1f549ea847e97431becafa4b93ac7241a258cc8410b4e2c625bcd51126092d6e1b4926896a31c742749069266e467432f95531f0e5a3cadd4af58bc614d226dc11705f50ec61d884db15ea0e0c55b4af589b60ddc5a8838515ea29e44e88b5b2bde05a47994b5b86d2573c5514af589b62d441c283770e461a74834855513a22bd453c8aa30a76338c8574b518762136c1bb8b5f14660da4ae78ba32ca6474c3fd88a11f692bd656d8b8d15e92d0633987f296334c4c43e41bd8f8a06f24f2c5b124092666353933a932b0c8cab143b18762136c1bb951b15652136ac181cf0df632ea1d8c4db109a0e041d8962316f245143a58a0d06c60dac11182b1262e2c62426c3b10ea6136c1c482a70ea6136c1c486a106ee1c1c4cc88951efa1d5c34a864d108e411c7de8571109a265453c90c1057e0d2c21b95a0932b3e644ca8b92933345143a58a0d06d22d024cac4db06ee2d44b368b5887630ec41b889e507622d6c26d8ba1204616bc3788665132a2664aa1835e97431c1cae688a70eda22a433087470c8a274455795c305624c5c5334b5b8762136c1c08a5293cb136c1d883812c4646a21d8c84d076210c426d870706ee2d6c15f937f057e1c1c4f28a2d04361a5cae68f93111622a41b38169108227d47c385ed2bf228825adc9ff15b62d64ae688ab114e422c3b691e12c0e2c44b4a8b5a87632134153870709b60ddc53c8ba10d420afcb2a83b1145a2ec41b4951120914a9e19182e1823a0d9417050af84360afc38384e310fa1fdc434834302fe42ba93cc757242f229c903c76d2351) (q (ReplayFast.packedGroup 6 0x12c249416b865a05aa4c1c29b249d249e03d8640924b19ec36448b78bf62f0a445d5cf14a121763b991d29073370c7444809857e46647e44803843640547e4464f8cbe159230ac6e120d512be20f84d68697132c36642c18d4a01520ebc3792b9d05ae10782fa8233277408c84e3095e299408c84e105822774391816b0d3a075c1d885550a8233947b6857108623fa410c8707057e41642b6837702d20d2c3fb884106ea185439541d7858205ac358811909c613844ee919d229644d4327889d112a21447de81d706d23f2452841d7941628948ab89de82d72774391816b076215542a08f6d03ae15c20b5c11909c6138416089dd233a452c89a864f113a22548458fbd100620241b48fc9124a249c0b58af690132894b4489e29007289c57c874d86d23f22327d1451f6a282a322c47b1529185618e919d20d61b8437693611c6a0c4498e8fd71d9116b6040939a895f046436c832306ce571a0ebc4310232138c27082c113ba1c1c15f833d0ada05a40eb8fb506d2226c44a88411f7a447c1a285f706ee42645548e6f0bfe17b45d241d7944e19bc73787471446226c2d786fb0cfe2104257911f0bfe28920b5cfb51136210444e884f21160da408c84e509ce1c1c33795ad0bfe1a1cadf874d064e0c94a8581d702d516ae38d8fdc895f1a8c38d882c87871b843af4119858227743838723057e04641e183b10aaa15048808ce310fa21ec44d88871f6a1d1c88f866b0cde17dc5ad89fa878704641608707057e0f0c44d8895105221f48f38fbd0c9e339c598853b2202338c2ca919d18ba2ed44fc43c3a28a3ed43a5874706ce19bc4f789fb0996070634e954682331c1c15f8b2b0582277439182d311160ec42aa8541116e193c2d486450b5616b466d87470ae2226c44a889f087e20a441888411f7a1dc4ad784fb09f2447c39583bb081217dc19383250786202440188050f9220e40e0861518de480c08c906510ba1dd451a8191095e164208cca231306046245bcb2b10fa21ec44d88871f6a1d1c88f866b0cde17dc45b8a3716b71a74875488b8582277438382bf0b02222c32785a90c8a1d1c44d8895105220c44208fbd2b5e339c598853b20ca558c7e08ce309f20c9c19285950b26102462e8cd7176a52b2598c2c113ba2cc41b4926906ee42645534b31a33a2892445cb2b10fa21ec3be889b110e209c7da87470cd619bc4ef926b0bee2e84337962d111628da4efca23262e289a4d6c1832501255e10583a891171a749b8485d8d461c6c2f88fd125251da62ff85fb16610b064ee84a30582138c55642c191161ac42518707057e277c5ad8b2b22022dcc44d88951052210443e91e71f7a0b04ad784fb09f21cac393864f0b560eec20483250bee185442e87690cf23e9437d89fd12ae04623b4ca3b135a04661b48119069205ae0b5876896e745147da8a1496b7222c4ee84a30e0e0afc29d8a2b16563ed41b48ba7113649a48f3837917522e7c57d49df9116277425187070e460afc33d89df16b644047c5855516e62cac4fe8a3b0df64ec42d4864514821d1c30d889b2bee3e927c5c9df22021c1c15f8b2b1116128c7c58fb5113621f42b78ce69f1727f498b8a3a96b7277c44589dd09461c1c39182bf14562d6c2aa8b73a3ba3ed25adc4a316f22bec1bc8b5a93bf150429d83b10ade10c4904488b93ba128c44583b10a82277c2718a2b26862c9451585410e4615541b483751e45277e2518707057e277c43e889b24e9277e44583b10a821c8c4ee855519c522de37d854110f6277a445c9dd09461c1c15f88b709c21b642718bad145649d4737889b174e2104ae18b25226a222a45bc58109461c1c15f8b731f16226c44a8829108221f47de95af0c9e22dc29d95631f8213e419383250812339c67185930b2a335c62e80e1176a236e46d90ce976b0da45da48b7857e1c1c2518b731f16226c42087e3165627745158ba7116e222c5924b7389461c1c15f856f16e649d63a38fb50cde2912904c9dd09461c1c15f8a2b1f6a0da444d889510fa3ef432795a11f05419602480450a312dce44d8b5199ce21f251ec829108257d24eecb73266e27724f4d209235127765b9919d13ba0da47da88951f7a3f2444d87e3116e21045b9871d1fa21c1c39182bf13d239bc51e83b1223e17fc52b4a3d8e3a3f44a9490690caa29245a88a5493d31c747e88a5893bb2dcc8ce89dd07622dcc38e8fd10e0e28f43378747113622544208fbd223e17fcaf7906513d128f64ee83b10a8244045b9871d1fa257bc51e89eb13f605a47f98869146e1fe4845969493cf0de452c49dd96e61c747e88707057e54a489e906926ce198432f83771f0e05a44eb866f1cde1d1c8c4889d112a0d8c1b3884f1f7a21a44f389dc96a31bec5a84b7396e657442518fb511361f8c45b8a7096e757441b48fb5112a3ef47e4889b108222744288b73094619f41588375262e32cca4b92752a5e2bac90a8b06a92f3f2425187072a52525c88f83b0a92f17dc2f68a5d157e25fc2fd8ac4a62f0ac41ba918b039e4c5ca758877044a525caa3532b8782587a902c61b0ba12e0603c84d696e75744251870717020ec42a0934316e64cac2d78ac906d23ed444d889510823ef488f8fc90bee17fc48b8a9314e2297456284310cfe1bec35395db240a266433482cb2c254cae25196312c45) (ReplayFast.packedGroup 6 0x521c2b794be8a371be40de885f0a361b8cb10904f1601217e134885f113a46a24d9c22304ad217e42f8851037a2174134491186f62b8242ec67d05620dd490a484581de4a1240ac61503791d3631e86ce8c1319f4a7586cc895b1b94370853488570dd41d042c386d20dec42e41bd8df22d3454f86e5058644d437c81bd156910a6a548845287d06f63a68aef0d1209a40de82c3086246a444e884f211619cc37c857515562c8456185f90e12412481990290d6a21e412f849d07aa567452d42c3969a06f43a686f9058616042ba8429175658dc5cc442985861be42c08b4d16862dc426a84ab0ae23d9a1a0c5f915850b0e5a686f90dca0b0c5738b9485872d3437c8a9f0e9a0b0c57786890a0609a433986f9234a46a444e889b112a214440b88291efa0d043ab90490daa2e0c4db89b3147e0f0486684f909fe182c304814b295e12b4053844a868309a48d4889d10a20b0c8d28aef0e9a0ddc8d383410bf2433442f434186f629f2161c6f9158e1be442f8aab228a22547be874d209e1be413485a70e9a19cc3449145113a225442890cd0c1648bc271870b16563df43ab82d3122220541a08863085610a401b82c2969b1d340de85770df22b1c37282690df2186442f91351569217e37c8a90837b09a48d4874d037a1a247d546198cda0f045a691448a37229c3b68618837b1be40de851b173106f65dd86f90e9a09a416986e50379146e5dd8619113a214413486f9112a3df47998b87219a17dc3a6907d178e226c41886e1234a1a945d585ef0e16138c1ea875916560c5428d4619a35209a20dec6950ce6169c89a8b870782451444e889510a2205cae68f7d245e4334a69907d034e07ec2068619037a217a5ddc2690df219cc3a68747112a3df45dd8fb917312eee37c8bbb0e9a09a43398747112a3df483e8ac1164215548448baa902b2a048f18a5a8e9b1d3456e86f90dc23f7454f474d902a2b7437c8ac70df21b9489a8ab504d219cc8d4889d109e4c942fc8ac30d4622547de86e30dc23f4452d902315021d344ec502ba3722a027ffc6e11fb92df607b84d8969b40acad34b438dca2b9a40acadd0dc23f7457782690df21b943af86550cc2197c2b68b43152219cc1e095a7102a205c41f889d245e1d3c0db83632ae52d0e37c8a9e95df1be45634ae78ae23e5a56ec6f91595283e86e90cc92df17e498d48a381fe204e0a38ffe8ffb0da43f942698df609a437c8abc8faf1c34409436d8dc23f42134d3b127364a9c45183b10d2e1c044b78757114e1db43a3866f0cd6191c3a588ad0ee222a441488ab20121504442872b223e2d3408c90df040217dc37d82d30dc22aec88890e9093a074c2c8826704d2053406f829700861f5c88e87fd08120db40c2850092df0dfc953496d8dca465a451c6fb254e4ec445188951efa413c4b683770232469c56e496d8e021d5c4a486850d2a2c14aa384c115dd228e4b68373114525b68a28b4d0df6228c8d39583141e25bc4b687470cd619bc7da869b16f9283e37d88a3169a1b8c811869b0e8e19bc55d48a38df64a9c9d891451e662d0c50788a315cd4fde20b820f0c814dc6218856ca6bf11a42b852a7a54e46745a64fb586ae420cab981c52071228e34b821b06fa0da44518fb4a667012402389eea1bf00d401c8500969b4ccc9fb86970e02437c1bb87571156422c37d8ab903b25a2455d933321be0ddc5a6836f27ee1a5c3808757114e1db48a286970e021d5c453876d1156422c80486fb0e8e191c133828f0cfa2ae454587d3044654dc2fb82571fae1b3c22e8ecaa6674d7c953c6fb157d437e8d38b4c96c30fac29a4b4da6be4fdc37d8b4d17822d84380869706fa1d5c453876d1f6a28d25a6d35f27ee1bec381811916ca4a9c1d8854126c20dfc86f88850e560c741ba8b4ca54f4d7c37d811916ca4a9c9fb837f0df63cdc824856f0cee2d0a953d35f0df64ccc9b883b10a820ddc9fb86fb0e021a5c3ab8885114e1cac3b6831d228a1d1c3a5866f06c604645a6cb4316c60ac448f83a9169a063c953537186ee4d7c37d86e502322d9453e9047114e1db48a2913516854d7e370875f0df61a749fb91b926be4dc4a56c1d9268548c61c192312341525e1b7835aa8c745d48a2545f8d561d829fbd39b2763478c37d811914f54e6e37d8a54a6e3046453e53618e0619bc2ff936ca6bf04645b153438cde56fc9af8746a66704645b24af38d161a3457950958dee425296cc62b0d9d425634e871521294ac63548490a4eb1244935c41507ed49a604c8174a1ab0ac4b2750958cf218aca2f90d50b9a1b1c84a873ca49f1084a3152098aea1c2c83752038cde46b483748978c560ac4367458b894e19bc2c588970e8d41968329144a3bb1c043aa4fab912a3df47d551b5857621ea8ccc76f2289440608e95fea0cb22547be904e84d708140d8826b03c540560f793f68173022405c4f8b8ac21bd2737c43f28dd38d609c81350e324bb26e1c7370a3e1bd266dcee71bc213dc76f4cd782b6048a114c229236931be2fb8c5d8b7a436c8d44bb5ac7e095a1a5c67b06952e862fb9524973f16bcb3e4b73881255425adc1832b0d2cc6260953895ef035ca7b413380d604ca511c375266522e638588b893f316bcae049ef8e1259324f1c67b2c11277e02592d885cf108c95841af835e0b9a4eecfe3010a))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c014807d097e031424941a984d246a40de870706a609a4339826b113a21442dd83bf0b7a06f444d8841109e0d1c16987270e5213cc5708b2b0352086422490290e4e150c51f8fc109b654a44c844db8d6a038c01b90ac889308642ee889b1082112210cc1bd113621041358727147e0d4c7e08219068e136a224c1bd023209ac7e083470d1a177c36a896d0892478c57d46d594fa478c58545df8d162bcc8f18b4e8bbb0d4c134826b037a226c4208fc104320d1c17883b10bba1a1c26d45dd84d206f444d884104d6227442886730e0616ec39384f3165645a484583090bb9136ea948bac86a709a4135889d10a2226c420908b136608641a381bd1712112c5c28703206645a41848b18843309ac13489b304d2086444a91a885e31c0c4f44219909206f41a3821908962e1438182690ce609ac1788b772352227444d8851108216ec8b487270a6e13cc40a8b2b07aa0c242ef4219837a1cbc1dd8add076209a436a826b068e1b9433984db0e8e226c44a88411f7a447c36b83630cce08642b6816906a60d24541472f84d609a433992670e8d1b56514826b037a09a479984db947e0ec43398747113a226c4288829108216f488f872f036e1b5418e84db09f52b7633d8adc945328a4134826b0cf619cc1b19121113a21442dd83bb15bb132c42fc43110bd28a6134826b06c6448444d88410dc60d1c0de83b1223e1c0c7f4869b158926ce59890cc91b7226c8a246fb84d219cc0de8a3f0e8e226c420870726a10bc67e09207110d09ae0de82690c0e0d1c37d826b171217ec5e486730bee45145ca889d175a205c9138b9b26560bc41d846fb84d609a433981bd0bf60d1c37d8b8511b62ee451f874716e222745d48817265658dc5cb48db84d206f42fd83470df6236caab8b9691b709a40de85fb068e09ac37d82f1170921767da91a68df71a6c2fb864b8cfa43aa135c269037a17ec1a3826b15890bd608c8b6684d709ac0de82690c0e0d1c564426b8bee09ac37285f70dc243a49be845d0dc60bd2307cf230c1b3a1c0c38d48889304645ab42f5ac420dd4949887685e3109c13483c1087e19cc0de91a9262a2e5444e889b10a2205c41490cd22ae1124af085f713660374134922f006e06f4866860f0c1a4c541e0843f068e1bec372864b11b63d3c3928ef705e20bd47898df90312217452248db8b0214dc2ca85011cf6060c0a388da93670d1c37d86e507d255bc1e883d31c0a1b8440a8bad29662ea2325c49d1ea255bc1e883d31c0a166a28dd1750e91112e1a383c3037a112c28ac119168d0f0e35183c28897112c1a38a9288970e0c84c44458bf621e21a3c1bd094609a428a8347136606f4372837f088a478c5148b2114ea15dc1d8913514e645145a1889d0a3629fa222c515136606f413486e5088a293489a83b1271615d45908a50888b19cc1e091451686227452c8851102e1a6c225434795ba26cc28a81bd0e0209a41a3867315ce111451f8747110a227444d889512da1cac42888291efa2a1499a95170eae1b741b1836f0c9a1fcc53a44458ce6140c3808581234a15ec542883d078245145a18823113a225442888171efa43343ab860d0c96112422280dd09652b9e13481bd0e021a5493c43478a2a1b9456e91352bde05a40de83b10aee26cc38082690ce61d1c442889512da3df47de89cd0eae193434b89b706d20d1a56ec9b30a2a06f438082690df61b9437186e115ba2b9c543913508620ec451f8577152a2214352911f26a217dc55485f12bda0a046e24ae795ba06f43809145112a3df43ab8697170d2b7628a81bd0e0209a4372853b0aea15e41d89135172a2a148d48885112a3f049a88f7d0bee2a3c3ab84c10d2e1b3c1538a4c936714540de82690dca26cc577870115ce17ec82388ab1152214442091571f82447c56e8a8695df26cc28a81bd04d21b945144ae7954e14ec2ba8b71076244d45464a2989460dfc514853b0aea2dc41d89135149a478c53949b3837a2b9c251837f136606f413491a9113a226c84588412ca20c348b44ae7837a09a457384a314fa478c5778a5695cf06f413485fb0e021b943708ae6973317dc5074b958a762dc25c3c4a314512e0e8278a5096e30f048a2918f23652d362fd93449687568c598d0db22892c061bf951a95df485c8274ae7a4ae411c1ea88a90a5621048ca41918322062a570c60f03f216f256ed135076109ae33d86e30dc21a6c8748fe904d61b2a51fc5410761146e428885c8a2b09a428a921720f914561348515113646a228ac269242e21040de87010a361b843aa86850d2a1a5c4d98515037a26dc4b68a2994ee478c52849b794ea478c52749b394fa478c52b485387d6124240ac6e50dc214aa37cc4371661146e25181bd84d220548d488951efa214c84b851b1366205442986f904d219cc1b4885b14b606f437185772d322a7a429c81504d246a444a8f7d0df226dc8f18852936f1be454049b38df22762429d04f14b520663858a28902b205456e444ba45e43340db85f705620dd4a7a8877093a028c22546098a72490228dc6f9102a146c134860917160f045de81bd0ce619f4158837510ba442c429883f173a206444d8a47084e11243a78369014626cc5b4485f8ade1192304c6f90a3620547998bbc8a37217c28d81bd09961be415883752a8e1b3c304865f0d36) (ReplayFast.packedGroup 6 0x45d69de8c1aa2d30bb412b451b8a361ca28abc20903c9445e88b8bfea2a707e40fe8c62a263197432b86c8a2231ba4371873ea1ef0dd41d4429783fa037c14b4c518b6216cc29183f6988b314462242ad853e0ab48204cad8b5e16c465650e9841e2124211846ea1bf1a343438b0a995b2cd42fc8b3a991732ac6568581189a03840a7874f295e226c282952a980b301427b8c8aa1bb31cc65282db183543361049040a18f16bc2d8807d00f618ea135c5b10b6609aa5e2c5b1178a181c2fc8bca978b16bc2d8955b178942b63598c96a14b16c42d786370dd21b8c1d490978e7e108c89450898216505283ac4230c754186a1e9045883e1372819d5df11b1405e21089909fff196c33086c89fe703640a3818303253fa620f90c50abd3f6e20f90a493df41f481889ee9f970ec455a4fb99d1a3db42c48f669f6b1954a7e4faf97da306c0c18c5e982330446a74fab8812454a799ca3f0e553bde91c874e9c0b19dc2ff935d22893716319863501093046746818302f238249448e5697f712e42494bc79b3e11ec7ab4bbd9ed23d7423a8da697771c642af4baf80d601bc2ab4aef886e2bba5d6c6a9085a126a5d5c06b00de44b42af4ba99a8e39440be8e0097371a548ee4b998bf229f25cbc6a30e36572a5b7c415083e12424bbc36b0e91212e1b591e10fca0b8a424c03f28a9139e20a928d0a4600b41f942218d02071c11043ed809a014429a41b983722dbc53f83ed2a522b244eb8a8f0cee139c0d48a6d06d60aec28b889b0fc621ac91b8ac7063a152437b8abb17321d0a273c8491216243427484e7206e2b5a424d529151e19dc376871f1582212482444e7921a05c44858173205e54a454789d709d24c048d782b906aa0d4416684e714da4f1c1ea955f06d6145c560811d1bce227444d908b0fc627bc186923687db13a45648ab30aee2a747c483ed2d222b021f6cac90e1224345598577153a3e240b9890b02e2275c27483ed109625dc5368b899712229c3b691a908962aea5c4d04f13f3478c52c4977958e16a41b591e105760c8c99f889a909713a438c89f9112a3df4823884986ee487a1f6c2cd1f5e139a0dccb6f159206e410ccaa90aea2aca0dccb6f14fe2b244c58437121624340dc817102e62aa44bb82c704321594375837316ed086656481b912ee06a44868173121605c44c584370ade15845c48363263207148f181cf0062296410c8b9b0772212c1ea83ed10922b040ec89ee97132a3c33b84e30e9e227444d885110522e245cd8117172d2e6e54781a9157648bc0db836f19752e5e163837324252e2627f83bb0782462c55d497793ae138c3858171025229b408e8b890ade2a3c33b8517113620a427d850920aa25da5c4c9d714da0dac08e81710252138c3858c11299a1d2a4c5caa90af22a720dccac9131606a41b782c72c6a0d7c7d886610cce012c028849b0371262e554870d121a242c536954909c60aec1bb908e92ef2feca6744e78dda553a272c3c1232106e64c5857912ed029e1dd918a814b047428b889f0f66063405280a70316226c414889d10a219dc1e08a0f245e464428081fb081e06e427284e7029e3f6a5c3c29b04a92dbe53f838316dd2dde81781a90dea13bc9ab803096df2dbc53f49f9a352478455d89f914d92dbe9b38b6f16ee2aa45599099158245243b191c714b21bac1b181d9226a1b5c5478857170b19dc9084b778ae62aa25b7d45115392db629b859096af141c2858e38969f02d433e8094969b0144a504b4386fe296a598c2c7292d2c6608e8e0a961307f49e64afb8aaa3db240ac69310292be61bd95ce845f03148bb822e95df1aa424d4ae9885a5772573c577153d2b9620983f695c30a3c14146d78e1e1b5a56cc1a90cc610f4af44ad7abd615b2514c7090eb92026375875e8db71c4440446d98b4e591a1a4c77306911b4e36c86d30db63f2a4f4c2490ba926462d885af0c7925b683a819a90bb0deca9047498cde1d22426c5f50be20ed4a96481586f23f240ec90f704cd136e10f84da8e5f085419d46fb83524c6236bc691202d1b5608e82e28bbf04a49e392468a871a7483045178cee460226dc6ab2121112e1b9884c8893024c01841bd86e606f21e1ca3f177a14e45d7436d835200fc01e830086a706a4163963522610bc608c8a7684d317d49fb85f0837b06a4163963506a506a61b681a9233a06a437282f1226a06f41d882690dc23f742a142f18786136c17843c3878606a2178c1bd05e214ec1348b7103521b8483581bd05e214ec5b6936116dd0db613481bd05e214ec1b683b116e20efc372913508950db62b984e30e0a14ec8d48b2b113620c442085170616558a178c1bd023209a40de82f103521b84918919d1fe629f2178c1a9037a1b8417890ef06da112408c838315b1112699b81a885e311240d481bd0dc20bc457c904502322d4a178c1a9037a09a437085df07623f4417885dd1611177e0d481bd04d21b948a1919d161217ec4d9913515d1112613481bd1686181c33685df0daa0ec422491a88dab06a40de86e50dc23f4489a923102322b5a2efc269037a2d0c0d486fb0dca1b847ee8fd1226a2b922eec6a320d1150e1788a9a8897112c54644db9ffe06a2224d02726490db61b681a8877f1c141ec869116990d4e42e9582868f1c14863426b882e0fd210cc3e907a2)) (q (ReplayFast.packedGroup 6 0x1ba432b86e30bee439439e88b68627048c1b183130b5e2c1c339837506e22b5457187730576048c1b186e90dde1bc4371834502d22b5a14ac311184107262d885b50412079a091c3131372072465381bb0de21b8c14a8c2502462cf417f436d8f6e064a091c12314e10a5609181bb19321bc42d785b10b6a1b8c0228311028631e40f381eb04fe09c47eb81ed04122fcc64482fd195e03544a98b35195a17f48ac4123837632642d885b505a60c7c1b68c7903ce07ac13f82711fae01fc1048bf31912504c6578295024630e214ac5af011e0a542fc8abe86db06ec64c82d30b5e16d41888c2506da04d403f815303a230021b6c2d3037632642d785b10b6a16cc081810b18024f040e88caf0106176465483f51f120fda0e4c1c906261bc41b69161096e2c541b489fc896f0dac1b38a0686db2b541b589ec839326e418981bb0de21b8c17e89330b621b8c0dd86f105fa3f5c0db82ff06da197433286570b6a16cc0e485bd04ae30241af89c1050e2ed404880e5018e00c40909447096e276c32e85af0cae0da45b28b0b16ce31bc3654b0b8b5e2d942fc8c5c93832b8c1b489ec8b7b16bc2d8828f05360ac45838b0d1fe219cc86f85bc926716c47eb865d0cca012c499829b050d26ee9d78c468b7b55c42de49b98b620c4c58589c10b6206ec64c86f1137226ec32e86650b5e195c2da85b30dc60a6c12982571fae31e4143831124f602446128031167a042c17f81d100fe2cee7c48138938316c437891611a2629f2189c5b10b6a09740f58c8517320c4c0ec83710b6209744e081bb0cca1bc41d4835f271a290459d8c8904c22fca59dc1bb0de216c4371836b16760bf40e48c0897330c4c12e81bb0dd2199437885b10dc62e644e081d9178a0e341ca835f148240cc80a8bcb0e7a0ac485250339932312c0c294051ae2301a80ac5b114821bc4332835f03761b8c18883231676470459e8d71184a30740c38bd0973316c42da8bc886272e642d885b504ba07ac1898c84978b1bc490f4b99978a0afc2d885af17320d8c1a187f90ff6422c45087d322422f025ccc1bb067a0974ac686e30dd206ec5cc873d0e7e108c2d885af056244a2689c36914812e662d88d1304ba2e62689c5b10b6a09745e4c1eb19092f162d885b504ba07ac64286e90dc606ec2fb873d04ba16c45ccc11917950c4e53e81d915c506ee0dd8cef202a06ec32e86650cae2e645e28313202a0c7433286f10b620a3c1c8835905622f245b387110d260de43f54bc58626405468981650376197437886570dc62f141089033066258d445b86c721ca0adc20f8933010940ce1088d1302ca0cec819829b161940ce32b8d130376197436390e5056e019c20f89331f9d2f1632b9015037619743328b998b5e16d436488b7066e0cc40e8825286272f141988cad0b6a16bc19b81d1202a199437885b106260e441ac903306ce2e645b25033996640560dd8cef18d240541c583970376429c7f88c85246232f27f8c5af0b622c2c58685f9160d344e0dd86e90dc61cec7f88d1297972f2c0ec8b0e976b1974332865705362ed280ac65d0cca0e5c1c582849fe306ec32b865d21d5344e45b8cee98f731ec62948b7978a16bc2d88ac7116e2f22647cc8f081e10346684c8fa4ba3382645c5af0b664ed263dcc470bb2316a602cc0519dd31ae33994b9235131a62d885b52749301664285d9199d2ee6a238124938326ec0ec893293270bbc9d5497b99de330c2dc8c7284d7301464741bb8b6206ec90887390b5e09ac8b5842117720e642d141bb8376484419893c10627199432b8252837709ac60990c7042a269c7bd921106624f0463485af0b6245ac8be842107f62ee42c087390e4616d40f385f70cca1bc41c8839d072e0d644bd8313190231fc63e8c6118f6311c63c8049029e038414d81bb24b62c520ddc36706d62d940dd90ce862716bc2d88993178207543378312932719b44c981d50625264e378866506b216c459d8a7d06ce329c14d837916150c4e02385810d0e1c4418985db198a331c6358c5310ae053c070876d219e460480a431383b21bc4332835906260a6c571836715a90c4e0238ca70626322a4bdc5af0b622f244e08bc3167e475c5b383670ce631e465481d5191509ae90887390cae09ac689897b06720adc97e497b8dd2197433186ef0b620134025805113761254298897b20fe264a135d21117721ce42d885b5042a079c32b910b04d642447f885b1009a26ec49993cb03b2264c6408c1f0a1631f27f8d211066242443198bb90cba195c36684d30b6216d410a81e71fe23f3c4dc893103b240cc60150919772197432b92110d9a134c332910706724bf25dcd2150cba2ee433285b10b6a08540f390909a2716bc2d8842127b92ee690887390b6216d410a81e70b5e485419883391772484c210916b242e344c91c8cbc9a2724c468952398b5e16c4210916b0d8a48c612f8c96a42f16c42da821503ce32125dcc6f10b622ee458181d918f60de490f8b5ea42b4844332865706620e441c593c104a5484e908833127821ce43328657276e0e641ce82529a2724cc6899382a42316c42d78637042a405c32e95468a2b14545c552078846477288bd11717fb060c0bc8bfca3bb084c4c851a5976e094a8cbd0bb25ad429e32e8657214d465633286570562094a507c673141d) (q (ReplayFast.packedGroup 6 0x9dc568456b81a615ac5fc4c038912300a2b5c56b29da30e22b5c0910cc61bbc9fd856a980716c42d994c897ef09dc0624bf5884240525f2c3ad07b52f6e06f8c96969307fc10081fb17ea321a46bc3ff0ef51d06201877a80c3330c8de8cc30b5e16cca3e806083371ba43718c2e80c31d040cd806119c207d46348c8080c3066c3a08be50336235c0fa8bdb0e82330c6748c8b16922fdc63f858900c12fde634874097eb199432b8c6322d22eda030c06100ba31a46018bd918e22edc169948491af2f6c0cd806100ba1d046618ce919162d249f48c1711ae2edc16982ed195e06145fa928f17d526ee07489ba97eb1d040cd8be591ae08fc6348c9297b7066c3a093eb11af31a4638419b8e82330c6748c8b191e2d242d785b317b633440cd93ef02ba2f949448c3f28762cf4615419b97b6235c6638cc11692330c6748c8b19a2038467085af0b66502c607803525521eec1e8846103362f925edccc117b52f8e3ba90bb18492f6e66185af0b66309c6618ce919162d245ed8ce91986322c647874111ae2f8c5fb8b49029e0c745fa8c37180e2fb43ba90bb184a31046059585187531066458c4102ba4a246214c41981a11cc60a4c379a26330a5facce91986322c647874111ae2fdc5a4814f0b5e16cc01a87790f76066c9f78bec83372d240c1819a97c72fdc5a4814f063a330c64580410b5e16cc9dd83d100de020423093f3180e1dd403290bb104a12c46628be3184a333c61e8183015652ac0008bf50a1642246144c2582f2519a603c035006e00cc64d8bce97ef31a463e4bdb819e31449f9809128e9235e6568cc28e83330c67485af0b662fdc46b874127de2faa3a0ccc319d22fdc46b86e90dc61d045a48c8b0b5e16cc1e8846117ca2f8c5ed87250b1215bc55a4bf78cca195c2d885b517ee07fc10081fb03ea321c6328c77047a4f925fbc1ed0b6216d465181f303ce320a46bccc1169231e46618ce91916323c46b8bf7169203640198cc30b5e0fa4a4d8ccc97ef2d24661818302f2305c6128c4091af2d2466188d717ee060c0bc8c07184a30da5fbccc319d2322c46b8cc1169203640198c79191e32b4a4d8c9c91af33045a480d900661ba4371874118f2330c67485af0b66235c7ce8c0f27760f441f48081087e331c94492a9187e1e140bc8bf69f3b330c3928ab50b5e16cc2b783d0999f30349448c3c91af33045a480d900661ba4371874118f2330c6748c8b191e060c6568ccf0e4a235c8674ccf998e08045a4818301b2330c02485af0b660f4421f8f9c99832d246618ce91916337a3c1c783015d328610a8f7a97ef02aca55808b17ee1dcc61f4c9b97ae4fac5ed4bb5809a2ed263ec049008e31f263cc14f029a3282628c0e128212ce632e866309224f9a189cc770626326a0e4c5b119822ce40e48607166d309e21f83d09693317c661909118f2309c8de86e90cba198c37785af0b660f441f484610a5612446678cd919ca33b42398b48984f46f42cd8c51184d42b68568ceea123330c8de8cc318a231e48484b398b622ce46604c278cae1974363911b19de309c5d9cbb3156931e663c8cc2a123197432b9090a1bf1b1c52150cd83e209849a350a586f6048a466c13f119922fea0988bea12f30144c350918d8e446c521507f8dd216bc2d886e30996166431b916b0e7d40562d785b1202941062cc8c74a02b1b1489444ff89c613fa7f8c209050d344e2d785b327dd32f69e48ac7197333bc8568cd8995b16bc1f44b498a0e2d22654c1630265329e7d1887e99331ba437786f10dc62b5a617c73f0cba16bc32b85b10c6e47743664c2799b233b42c18ce49693330c64591bd16912e466138c2e96931994378865717220da41b18b4906b20e5412b4c279932141c2848c269933331c2888c2a991305549154b918cba16bc32b85b1171e2e44339874f113a21442dd85f70bf217ec363911b158d1126026810b089131e620c93ba98eb058c0d04c6f81da0682628c5af0b6651f2612c105184930e633186ef0ac930969dd80810249308693f80a8980310546284bf38dd21bbc5e5c04d00a214c25e4c04b23f92f1620f93fc978711742b84bb38b5e16c45d94bb5820640ba3b9c04b0ee52e662d885b315c92cee51f8544961b47249e144498b6a16cc01d8448961708141399040801f1ee43e28797029207e416d800f023d2b8e1ba93c09383022405449bb84ee45da156c0ff055926e610a8739202d0d1637886e3047a0bfc9ff42ad828e047a0ddc65d0cae0ab40dd90cd0d9106ee0dd865721ca41b4104901683771ba43718c69037507262fd85f9158d06ee0e4873c824706ec6528123061a16c42da83451791254e35b90270e910d16091837703760d14677865d0cca16bc2d881c9050a0a9c45b863686270c5c6114253841e094a091c12306260e3465e48b78dd216bc2d886e3212e1cf22fec5b10b6a08140f345bd9376312a14ac29518e90c4e091831306ea29c2189c3130bfa16f41c08a828bfb0c4c1a285fc8ee700f42da85b30132041401845bd85a6199432e8313220e048c1b185af0cae16d42d985bd0ee64f040e48b87050e00eca2c809124f600c4b3f89a7025622dc8e987fb11421d3c499c66f0ce62f0a45bc6ef0de205a459d81148ee706ec37486e322621cf45cf45fd8cba199414281c9197116f618983458376) (ReplayFast.packedGroup 6 0x2592272c03b007e2b1c1ba887688830aec91141a78ede4c1a046c441122e4c1c44a8f7d011a139408e885d034d1396512837506e2245c2209307112a3df442e89368883110404690ff1851110601f8c0d0662087601e90fa811b023401d803f043e43fc5128375170e19ac341821d088226245f788d512e2253427184e4888328941b18c0b122d087601f808d067a00ec10f8b870cb2005c00a84e902ea15b2046cc2f007600fc10f90ff144a0dc45c389650d0602344ad41a792aa230a046c9170d12097401e803b008219dc983889d109e34346fc8c190882110c43186b9011a069c10e81f701b61f541494bef981a309c37b8bee986f268c4b88c2b8dee30aa617c03d007e375a616c1a9233530ae01f80410cfe1752614c94d023a23525f0c03f00822f82613c03f008246ec5f74c1782f205dc6864c0f8232257a606c955181a0d8c5124c0d981a00ec01f8c0f043e43fc14d896504aa1d243418681113a256cade895e981f245c2518c0d922e43fc5128955158e0d8c4b38c0b8e9222547be885c980f354c7aa84431ed5300e255935c97ef15dc5cd4bf18bfe267a28dc2dd05b6146a5f7d0ff13452fae33586730cde58044d1495586e2289248bc9171fa6255446c4be18dee46ea5efc68304a925565ef821f12aa047401e803b007e010414d8df904aa1a043418bdb13552f7e48b8bdd807a00fc87e4bdb878225ca48bc91722962f225ecccff1b7e05e46da4bd78ae63bf25e8c71d24d9245e8398916979b0e14a264bc9938604644b44bb58112034461080b896eb0fd429a4b39a8c63f02568c43f0ae1289614d958e8ecf19bc824428d809e012c333865f051917f647d857911e916f61d6806510224a2c1ed40118b7200445b9456b81d615aa1e6c411079915ae209848909b10ede130829286c31acc20691588627401490c81e284d7035ca5141bfa49a06a4a20419ba17e064a0cbc89b115220ba0a9c71126a504ce33a9330822b4dc42b8405b80b63d1c23a8f3e80b711ec23b8f3c8027016c08a80131872165c5e1405b822a004c067805b02a601841dd865728b2217cb14405b8026033c33186ef00b64a142b6405b80c20eec32b885f00b5017e03083bb22e9016e08a80cf0342016c009811502c601ac04086f10dc600ec37485b1016240bc65483b705622e4445b819b27922aaa02dc1150026033c374865d0cc61bc42d886e300be016c93d81970342416c0b18133076e12420cbc0610776195c42f4153873a017e6338bf101ae323202dc03b0b6a16cc5e4401397da016c00980db01a22fc437486ef0de21b8c02f877315ad017e06d8061077609aa009c05f00b64f2c5cc8bed01a2004c0678061077616bc2d88bf502a617f41ce8c1d17de315462d8c4718f6314c18b850b189e2e9413b8c4522ee4fac88b8a2482a7004c2fe85bd02a630cc1888c8482a717f41ca831280bf017c5f6405b97da037466c815317da036c0688bf1180604540b1841f00b61ba437785350aad054e08a805b17da03440a98c0317f1054e1ce8bf5083e1ba437786e30e7a14d495c41158026317a02dcbed0026016c02f85990b26315a02fc0dd19b1016e37486ef0a5e2fb4009805f00b6054c0cb8115183a165c616419798aa165c66e415380c20eec331865708da165c62f411581b6034400980610b5e16c408a8bef1892314c5fa8b0b0a1631ec5ba83c1174904562cb8ce880b72fb406e80610776198c32b805a80bf2fb406e80610776198c32b8b9900b711a46148cd119a6142403085af154a0f04543405382b60682009c05f00c203640698bdb00b64fcc5e68bf516162fac5ec8c0317c20eb42ec801317a2014c5e98101022a0f7c24c93d0822b300c5f0851117d1014e0308c0317c20eb43b98bcf17d21444a45887e8027036402d8bdb27e62fd45f580d3179a2c2c5ec8c0317c21764029804b2112004a029c0610b5e16c401f8053133d004e02d80d917b6034c5e68b0b17b24fcc5fa8beb18062f842ec804b00c21ba437785af0b62004c01e8153274614ac7ed820b1572014e2dc8bd68027036402d8bd317b6034c5e68b0b17b24fcc5fa8beb18062f842ec80cf0dd2197433286f10b62045411e801317ee2f7c1b08a7d0ece4292009c05b01b22f6c0698bcd16162f645eb81a500c24fcc5e780ff02ee300c5f083ad00a600e40438012822b2f4c5e781770cca1bc43718bdd06be04540129171068a0bf4a0989c6822b2fdc5ef833f1391016e5ed80e1019e01841dd85b10dc600ec11f856b18a2090c636804b01222c2c6558c7f037e16e466a805b15a230f408a8bb517ee303465a82dd032e0c3464f92d319bd2b4611f8c6d1ae24944606411581c215ac6148bdb00c208fc63681bf0b7233546288b0b18fe012c01d8091205e033c37786f1022a2b4418b8cb495a3084c01d86e90dde16c42d98277167251ec7f1815f0a5d016e070856b17b608fc6368c51161631fc025803b012240bc07d824300b61f1c3cd8ad118520c5c1888cb50722327a568ccab0076301a0dfc0e117b608fc2b58c6d18a22c2c63f804b0076024481780fb048632ac02d8ad1196a06fc3e3879b062e30a4603c449176a4fd460682dd023d06fe0d2805d037d2b465ed83910ad603845ed8c51161631fc1218cab0b5e08fc63686f10b621b8c64f82fd05ae2cbc18681d9196a)))) (q (q (ReplayFast.packedGroup 6 0x1dbe983876f2411248e00a822d29ad242e7eb862113e523a60af93fd11d21c642ab48e982be4ab2472c17f27f10c060d4830091bf28fc55a853915551896312900a91b300547e748d5802a493a461c51121a521de82d855c90e700cc5f1400f8292060c0078ff8801b1e3c40780bb001a0f6a063c489018d218e21f83ab07951fae05a824701291f5603e807b0c7d1d869c494588e5b03646124703880a10347a046d9806a00cc67d41bf82be06fa35dc0152c224c02311d2eb17f5185642087e90e0e0c8ca9283190bee2bfa23ec4270d1611f22e9c099087116ee13182611d81146e6be8d7504be363a272c29b24320a0c80194ea88db37cc0c18d3a843b06a41b982fc83cb1a0c11280b104a9032655b837b14f1023601b923480ef05140984075802a021485182130e7901ce00a80f71f9a428c39e40718cf218aca7f40678296142459d90d710fd00fe00a804d21b100f6291928d005a0fda01dd3ad08d9006631186c6802b005400c82b903520dd4b1a401980e600f433984e5011a0064498837904361fcc1b488d8803300640388363002a06a4b1a86ed007600fc03383910ec2006e32a866104b10066039803d224222547de801b11362104038831d00ea023400c81e31f921c1c60587288037006c0468fc9125d01ce03991a9007901ce064801b12ce1c1c046892309ca25a4038831d00ea00640f1803d0ce6169c44e889b10a2422c420887d2a6229f4aca85f70b7613cc3964071802a00fc10e40418fa642f47e4403d81920054020803d2316257a01ec01509ca02340398071007a00ec00c803f008201d403b81e5231626bc1ba806703c60bec43b828f06f20c741989535134656543468615133d079600a808d0082462c49440c990c60052033c01506ea563a00dcbdd0029005e3f58da8802b006c472808d007a00fc35d87d52132019c0f280c9002a24ac3378017125e1c0c706851b1d51079601f80410ba6549c2e8401580ce006403a808d00361f5484c81e50fd60052033c01b0faa4264033807500ee1b6431d47eb9e76099476740c980361f5484c86bb00ce289400b89b50bf2269200bc7d523fe006a00ac7d5002a01c404680170192364400c8075011a006c3ea909903ca005403880170192239401e803f1aee35bc6ad825f05ba0b6c6bf8d8b072e360a3eac01b070623a435d866f12762fbc47246d9807e010403a807717c21a0431f85d08d77019c485401b802e019c272808d00e601c403a8077126226fc4bc868d0cde006c4ce84dd094e1f544b98427228a227442793250d7221cc35d89c312d22f8410d86d9135d1f56272866f011a24c4346803b007e0104983889d109e1ae41478683129d006e2728067137e005c4bc801b113a213c3f588731386230c3ea84e50c322f844d548c389ca019c4df801712f201c403b88c312e613642508f669187139403389bf002e25e400d889d109e1fac43989c300e601c401f804100ea01dc61589af1ea216e475247eb89ca19bc04689310d1a00ec02086b50fd61274250846712e521ce272803f008217dc30395b913551fae272866f011a24c434686b509421f562b789728037139403389bf11ca25dc46c4017802e1394046893100ce26fc00d8969043623941b3866f06f2441200dc6bb09ca005c00d893f12e5006e2728067002e26fc04689310d1a2394039807100ea01dc00d89c306e2088ca01868110e626ba00dc43f09ca01cc038804100ea01dc46c836b17c20dc44d789711e25005e00b801b0d770a3c01d803f11a9005e00b801502ea1dfa31ec66f17dd006e4728067011a006c31e892d070625941b388150b5626c231ed0a90cde006c472808d0c7a237c33783770f5e1a34046801900ea0e0c0f183230e0e560499e8a7d0bee565231ec377011a24bc3d7838312cd006e01f804121e21b8438a807700ce01d438d863f0ba6006ca2683f717d62394354843709221d1c24e889d1136213c420863d158e268c4c495248c7b023435c86bb0d1a289449746158e221faa033c06711860dc431e88c306c61f5460784e50cf2580430a8bc88fab02344978967134a3f2485e87d48c7b023431e8923023224ba605c4e5011a24c42fb85fb2b2a24aa31ec8e509ca18f44b48bf18ce62fbe1bc87ae8c7b16dc03a80770cfa0ac4876919d0c79205610d881497b704645634a2593122fc24f1c1d90dad016e02d8d971b3211cc6ca49898c0e17ec4d8497189ca2f6a4adc69f09824d224aac17d1c85253eae48468929b17dc814493f807600fc111837127291396272893b811a237a272cb0109c924de08e9592922f1db498348d586e20942463c4ab1ecd22b638588ac918700ec01f8876915b15d43aa487586fa4882272c08d09ca24b443a8ac70946413c4b288a910c61f8c4a6886b11a921d604684e5125a413c453876d228a46a461b47d5807e010433c85d10faa17dc3e989b489cb02342728067125e128c491803b007e21d2431c03d007e06a41b78fa88fab00fc020920489cb019c3ea904f114e1db48a288ad0ee200ec02084e51276253c218867b15ba278c2348fcb147e24fc24e937e8fab413c4538f9106fe1c3491087d500cf19f403347d5807600fc3ea887512cd1f56453876d228a22a442087e300820c8c435872b147e2b7446344e5835200f401d803f09ca128c1ba8fa910ee) (ReplayFast.packedGroup 6 0x31dc2a885990da1322e0cf819d187631dc26893849907134c26888d90e861b141d34c6ba35621a2614c43b15b128a6a62885c8a0b1c1442c8841243a176c2828726937b061469349a98d2658ba4d0c3230e0e1caa4cfc1e3040e082439e49698782451c9174963a15614442f0495d8102470a4acce330886343a4a2cd0d088638024a1c20f042a0c024a0d0e316c924f6347868923f10ece20e83b3079d24e6108820d04a124d617e82c903c5248607e93f8812b0254952491d828a151486b8076922b196432f8453012a51c2487c10102dd24262d786f70de9240e34094fe86c307fc1b048cf82be51aa462c477017923061d0820b05f922ee38b861d112f1bdc39e47b588261224a6d47b18d1e28a236fcfa328c117a62f48fd687cf00cc01b8039006a375467e84611ba10b8e083837106c600dc01a83e706ea1b7c46089350f62460444d87e305760b8a3d8c903006619cc337895d0f6a258a36fc37506c61b7c45d95f1191d1b7e48183e706ea0d8c01b80350f6205a415f884b0dbd1ed6b3f889721c618ac22a88ce8dbf16a401a894308623e1c4a0870f09c61b7c30447b1806600d40c687b10f6a3ef44508f8d1f051f96337919324110f9e1ba8571118a0d8c1f384fd0fc90f9e481803900c200cc01a86f70d02243c4848fa50b9e3f5c1248d2b1a1235342ec899f1a8650d47ef83e707d650c2484c0371211243e4818033006e233c484c90904923a92484c033006e00e469485c71a7d233e34086f71f4a173c2f28fd70492350c69585d91a991f96467895d128a145c3f28c8e918b00dc01a88c5127232344ac45bf806e00e433985be91db3aa475185d91d25238e31585ec91b703c426c48b1812605d236ec41909b1188e2d6859c89ff00dc01a86dc89fb19cc641912089db224c818902c820f243c63584ed09fe2454481803900c242a438a88ff0dee1cec39e85370aa2152419883f9020e23dc38785a9007200d427184fd104e1df431182bb1279188e01a83d91bf913fe27f88ff122a18bc37b890300720184854862307f21c5485486f70bee19bc45888db11ee0f6447848db807201840df8037007200d46e985c71bed041e0839560916347fc1c183770e2a3f4c8f8873f063a236c45888e291b700d448e892105760d9c77b48b185764232311c7152152236a27fc4ff0e2a188c458862b1211236e2a496151bf638d2311c7150c4622c683589a08c471c5437b873b0e7a154c19b890921c619e434e89690d8d13fe4d488b1191626f2276c90f18d613fc47f88f109da00e403088f711b6188c47644ed8dee152438c873b0e7e18bc318833909da01446148be089db1c642a484ec8c4719fc2b7903d2a523f7c25c856f0c4657ea614cc2922dd326e315848c89ff31ac27f88fe9927152464944ff921e326c81688a9105213fa36bc37f0dad326e47b85490a62152438c91f30dee1cfc39d862f06720cdc0428c290072018401980350b4603c4686810722c5236e27f882911b5324e38c935889ff00e401a84fe98d700dc01c8c6a991f00dc01a83672cf11b7641487e32b5e1b741714c83a1b6320a646c2bd1095322e15880710c56072c36788a5189e0ce43a14c83806e00e42df4c81a10a1d2263fc37f1651005600a8fda98fb00548444c79802a3fa263bc0151b892dde00a8b7695b3005456c4b4d802a2d32638c0152a9131b600a90948da3005436849dd802a2772634c0152419319e00a8f9298cb00547d84b2d802a2cb2631c0152a7d316e00a907a98ab0054aaf44c7802a131a629c0152075314600a9540989f00548624c49802a42ca623c01529bd311600a94d8988300548514c3f802a541a61ec0151f9930ee00a9382986f00549ba4c2f802a40da615c015225d0a9600a82a4985300548b64c27802a420a612c015224d303e00a8dfe981b005485c486d802a21b2452c0151149302e00a909e97f700547bc4beb802a412a5f2c01520712f8e00a90348c73005431c4be1802a3f8a018c0150061021600a808497bb06a41c78395072654747cf89ab05f61bb416591ed0e7a058c10786330cfa2f74a21817497bb005403480ed2b164c3a36bc1d90dad2f261fe85bc95ff095c112822302e924461bf89108daf1b5c81888b895e715242cd413b8dde1bac372813a959f005420f909292471c646e148d78092235a033c40b00cd242e485929290ef058c43b401183f6004233ac6752bc1027e04f892288fb128423e426b808609aa512c1550341270e210907e909b197c42646db86f21b6a4dfc5752345047e09f811e91cb03fc47240c781d6031a4dac3fd17c90ab60bb82ac843b0b1c10e403d882a00f23e1c4eb0f85136e1c284da93631a2457940b981a202e24b2c38512c926ae0d491c0934b06a48d742fd83520bf2181c1a906050bfe0d482fe8dfb06a437e49a383524a524cfc15d02be1d0a4cec2b106e254da4c4c21f2ab125e614f957892e700bcaaa4971835232ea170c2bd05c10b1633c82c492d3134495049678ce2569a4b2c21f159d257e00a8423042642e24a7d42b0b0e56d249fc1fd274d047e07e811e8b8b06a42e248d781c2235a49dc4430e5924c609f80fd0a2200349ef40678b06019a1dbc1f122ca0eda298c051009a13a4298492f894623aa298c7190a6124b6028804d125713a4a744929a26a10c484d86831fdd)) (q (ReplayFast.packedGroup 6 0x217a6f4cc4705fd36266c48f1d1e2a388c4988de895133e8c54484a1152d28c60c18a309ac301146b04dc3883655a268bc0831a2d36e603e80790ab536ce211863f1a2f01fc2ad4d1187fe10347704d09805e079a122d04508d108ce12282329a0f345c6dc81791a1133ee0b2833a97b327241b389c6910322045ec8cfb1a2236ca5fec185030e341a4a5ce630cde252c3a84bd39b862722175c6550cc219741758254979f445c5ea8bfd179e05dc5e949ff8d0255323c1c7831ff127d64fa836713fd16ee2dd851a9d7f10b4a9d4eb3829a400212cc6570cca09626decdbd1b913a5632b866504ad3a2e4ea85ff13b1381ea5f80b49b9327544e989cf139a0efc4ec4dbd9d163c9c0c28e069b5b19648ea4d3780f6453a691c6552cc92d6e6918b5b1b91348e69b8187030a34225adcb5b1a452dee30385ff16f528e63588a3899ff36b46de4a318d6228c467f84a7141128e69ec8a38849710541fc4237846e092a741d0990d565a5a73ec68308d538ae07c94429783169c2d48bc08473093411c4b2f8cb257223b4c6b10ed2181c5974d6b9d0635ac23d8e7c9c371e14a554e0f8cde4d743a44d03806a00e40198d029a4351e494c8f8c99eb33d46904d61809235826dece0f1b56050c6de4a899f462a22293c6b10c6e149a305c3f72561149e293860b1da2149c74a4cf581be33d2690ccf501c6036c69048d78926105446b434186822af42ff8ab89c2b38547798e2b06223afa70aceb31c360c3470a4eb3861e0c5c75943418c0e0d027d4ca7506ce298a7cec5b322053de607080450282528ca4a4d5f808a357a46bc6a9092e124c21a83f68e0703840ca87bb0f7a1de446b87029af7037c6bd4e9b9d3635ea6d6c1471b593a6e0718f788a4f07fc0fb81fd0a4e3a6a76ec0891ff24ee43dc40a9811200cc3bc878501513b6e76d8edd07fa3b8276dc40908063b6a74ac5271d293e362da86f48a4f149c7554e9583f2080474a4d5f808e010c6af4d55809e08140424d1381ae03846aa4cc7998e344a3f7c2010fdd398e7c68ab49c1f05240a3813f1c1d2efe64b86f48c17184c3058601177d24ee7218d3112763b7a6b4cd691ed6100c7ab4d69881a0ffc7af4d2d9b024a0469847958f2a1e6c3c4878728c21284a554d1b9b02527c7714cf599ea03640708d2c99eb346c06e8e6299e733cc6b480d11a3533c667a8cf11f393e8e25584a7150933c606e80d719e13e7669080d11ad533d606c80e101a633d26d6c14d028236b27c9c04b01ca02126bdd26524c235ea7c6c5ff2c9133ce06c80d319e5254e33789529f070b241658c4718aa0ee26bec1431b611fb60fe87ed028635f279fc1471e7d1fb63f682929ef303546b5441180a210440424f47828e064a6b0c0431ac13d0606a80db19e1308661094609e7f052c09f8e1086db02ec3c4836c9b5f05040a78dae8e8301243a047ef881e1fba79ec6811e231bdc7d24eff808a00d43b58efd8f3e155c281887e9ddf105429181590ab93b060b1946a91830cb44604eb588ea527c97389b49d5f03743b587790f121e14a30849f01553aae7578eab03fe07c475a4eab9d5e3aac0fa8ed09d5f07cc10081fd1d5d3a9675b81f11da53a6616c82dd1d313a760ac8b4c8933142ca10849907c13a4e1398e71840a078a68ec37f149922065ec818711010c6619181d9063133ee0bf818119f52f6668e8bd8926311ec4984e3f87fe11cc4984d9788f6365a6ffcf671a9e110c7a84df79b0211d47714def977a11dc2398d9c9bab07e40fe8e9692ab25546984dd389462912618cc3110f9245e3838727122e221a6e8c637082e1794aa64dcb8832137a6e2c331074537066e08dc506f6276a6e2cdc11b860ddc376945e9b870de44e24dc1858e2722641c5490b45229664184d109a6229446c82b5074d36fe0b080f511a936de10f8db58b5e1a0433442eb83520baa6ccd1e9209d005602580149b2f03444984d95875a200440392b307b93646100803502924aa26c7c03527e12f8e23092848b8f03c420c946c883b03dc362842109b109d60d58275009e10742e3823117c64c8a0abc10b02ad362e07e93d09b0726342a58c3c9aff4bb49b74d4d82c6155a4f8c323158d27864f88a1b1a9a278268acdb71c7e060c68a4cc39986384a6bec149029a36aa6bbc17d02f237026bacde51bb60c446d845899cd63bfc2c48efa9ae3039c07483a69adf013c10480849ab7382c0bb8e8e9a9b0aec0a94d438d121c3435c9025204124fe0a6893e9a5334a471e4d3f8d1a1a2c3438af09a7306240c38dca9a57130c25f80849a531c642968cc50e760fc48b54d13a5963da267fc4ab093e2872518ca31141a128450b496d840205344b6832a99fb0cc498e82fb037e47b2670c37f1389337e69c8def030639c266ecf111bde13dc7904cd586fe2962669c50912393346a58856c999f390c72886b31cb5331638c8cc4999b367c05c8d46998f161c2c28f64998b585c39d4cc38b0e38ca5afc37f14912c0e6618b5f06f22c0a661c37b06fe2b6a660c37b14b90c6638683189977086cad24cb5995e2a8455b8573155932be86085770aea2a52656c201287532ae1fe911c9953020c03f855699471c343ae4c9f85762c5213ec27d224619a261bc4e9186e15b264ec69f00a9323e1b387d6991b3a7477782db1bcd322e0cf819d1916) (q (ReplayFast.packedGroup 6 0x197c0ea91ff0706041c2b4425b8c7a23aa083c093297a05d2011c023072a47fc43b83950ec61bac3b2865f21fd008e3588023233a36cca278d9710ed008e5e3914d0cbe195435881d521523d048ff838f01da058c0d0859508ca041ca75929d041e008c12d4107978e058c0ea80ed03421ac48548f41229a197c2ca91ff0e2a0e4c32a8465233a1c8c083843f0496452ca048466978f07548a6865f01da058c94281a10b2a15a2233cd610aa216047f7873d1ad2424478786f708ce0f3c0f68e4a977b37bc5e38bbc9f033cb46c68e731be638a47958f1b220a034c4984f41883e166495f4f0f9ad2367c7ab8e331ed23b9406a893088cf37bcab3828b81ae038c6c04241851603c42d041d588ce09040ea8ec18ade155275cc38306e2471a6c4c6e10ec5119e12081d50aaa119c8ce85a10972583c793446782c6513c233855a848347440ea82411fba1bac3588d891a0a3e5a6c4d19d03aa452c1208fdd0dd21aa446b8db91f19225e3098601158509060ea82410d622df413b919d049614dc6d988971bde35aa120d19d03aa1ac42aa8db91b663ae41208d051b11090612093270b413ae60ea8e9b8aaa1ac48ce8db3289e365e2ca8f748c9f1d8c3b286eb0c9d2df620f8b7c84ef09dc8a4907884fb09f47c04d89982e3c9a6b5ca9f26c22a6a06ec0db01ba3b92122c2450ec511b62368e729a0b107c2c99000982f436c7d14c11a21e2ff660b904b1b7509163b286ed245107560ea83310489225e6b48e331a8e38047ab8f691b2e367a122c1d50352091438a919d0d620bec39e820f0846073c31d44cd9a1e060c6d8424586ea0756854824523fe0e441c686b1229a075460886610e2a133422a953d112e4e52266d0a9048a47fc1c8838d07061ac48a681d51822197c3308715257615bc5d79395112e00a4017958b0c71091635890a9229a0754608841b048a2ff41d481650aae47fc1c18d05099a15bc95d4d05883605942ab8337288e510c0ba938897fb1ac4854914d03aa30445fe82451a0918f6470863d11cd34168ff838b0706453433086551fa642a438a82552006225c014958b019a0e2c6ba90a2912f55b494e88969823197c32a8e9b08d2164c6084cf39e8233ca608cfc520892ff638a8159026e00b4087810d21b1091632f865517fa3f14760824497fb16542cc92ba83ab1c5486091ff07063e743588fd31e1e30441ca9427072233fc8ce8271071a26ec854911704960ddc78a8cf10ae242242c08d5903321ef441181d517fa061c0c284a1128e50fc68241d580b633c46b08d8919be1284a518473151a075475c4d599ab235ac250811d14c13e7620d919f2c06564437b8f9ca207061c0c28d0ca18347fc608914d0cbe42a438a839507221594372873d083a28c62d08a309823440c7878fd3215247fc8ae8c110706453432e919d04960ddc38a90c11e29445e2c984d4a18315c484485930ac2445c86d87390e6a49641d4929b2181445e6f78d6a982347fc8548fd30706440c88b85531822422288bc6b109aa28c276ecedd1c6d44360a381411b61441620484031e85440e8ff914d0cc219541c78256a1ff16542b24fcd828e05346f24f15950a293c5318a750ce21eba787d14d0cbe3c54787859521fe15b4379914d0cc20d7c4408fd31f9943fe78a8f0f0b2616542a9914d0cbe47fc7e9856d09e204dc1c1838d2112198432a8ead04aa1ce48018d74a1fb395c704817d1a9d3c562b88f0fa29a197c2b44d899e2a36241fe8f0ea1f74efc04250f1842233ea876c44b2642087277dce331d8e0c4477d4495988e0c0a1e6c3cd26461252233c41b08cd43ae6a98e910306383286dd01503063fba86cc9092ad9435e37189a70e7943161b890c186ea457a175c6610caa09541759444a17f060c69850bd859a00c285cc09306a205d2727ce851a8e060c7004a319d1a353c7b38a311c11392e0118c0e9acb393c6b284751c9542ce4ec8119139142ae83d8f26a14b1acc7a5507ba0f63822851c96506e20dd4844509f8f6e1ee43c490bb24c61cb467b50958d6636a2849c177030a391a848c13f0292387a7e7cfa108ce57ec277841b236d3ab67d18ccf1d5a05dc7e75089938e272431e89c49e83037c7a0507b9d1a05dc72b4d759aea41ec886508382fa05fc69d507f8d06095a83dcd7502ee412e0c18d18a07b38ec70c86b31c6540ee3598f3a9d371954a884d7b9af63a6a81ccec31d6e0c3c70b50379c5a385c1868e1ea06b08fcadc503186620bf2817d3ed184909de13b9078a04b3a34794817b1cad01d60778074918f272c46389d09be305ec0bb8df0a02b34c46a986b31a8d1576037806b0ab9402e67d83a69fdf3fbc6f0500192ba15727f7ce0d0d663802730ce131cd60c447304edd8282353c76e8da49fd306a4177873c9eeb3d9c77486b31ee93f8e20f84de9fc31ac42d885af20ea32e26b3cd671dba34627edc0e900e93f3e6f086b31c193f364e586711f8327144e48bef138d39467428e0102ee394276bcfb11ccd341e6838e8c9d5b333c7d181771c0116ee31480848a3716ec28d8ead1dad3ec66f081771c853e8e7f08e669f1b3e040628659005249d2793c9d5139e27347b089d89e3b2a54ae78a748867119c01484332975286e343868b14353bce6b7827f01f13b86889856c9da3273425089ca9d5b09947564e238836) (ReplayFast.packedGroup 6 0x34323a0c1ff01be050443f8eff0f3e10243db8ff91a810016518910d1a1e386406c8a310d6238ec26681ff000a1ef47fc400580661e3c3a08e31000a13543da847128c2358a002c787006610fc22a80ab1c5e0014a524e8b8e3228c47f7903d02820114281887f0f4a3a2c7c68f9d9dca3bb4070840d011a092474b4f8d9d1640f4281871914623fbc43f879f0f6e050467a8c17032a3b942c38b0e9d1740f4281834d0e3228c47f7887f0f3e1edc3d280350282037c745903d008a3a9c7b585711f0311847aa94a303ee09247544ea783fe1acc3a0877b1eae10245e3846128dd3a2e0a09015182e3fe272ac1931c731edc3dc879f217650dc0984dff8282064a6d9d4a308123daa518cfe92499231e7d18503199e05e481e81410202066e0cd8130886724649998904869b33a41a688c70866108ca464433869a10cc7fd943d2a1a4a12219c8c7069a10cca87815f1f3254345184d1181da31d216dcea705b6382a463cf7508670d343588f9920c10d361a68e8b0e6a392a1a6c34d1d161ce41d387351c72153c38c854d0a06068407680e7037e231c27484331caa37fc68848c79b6643f44634db3887e34466d98d4f1a223692745ce391ee936ce704887f1c6d0d361c78e390e3213a40df8f750e6a4bfc92c834d1f023a2c94d92691b653e0683d8fa1118d3d064ec89db09462722793c0d30329253e070894e9e3b1ba486b4c9f857e327a660c37919810b8e39182e2918b035c46249298ade24a278ac66f2649116607684589b5f056c6374c7d828e36ba0f7c1ef2a0110be21796568f871bac0df41cb8c62072a27ec04b18f910d621a87c288ff19c423f40a589fa02921dbc047076d01ce20f8072970f087c5c34b2d8cf62cb273fc15f1fe921ce06c887286c3038c1b04e058d0e38122c5c9db139a27442bb858a88673f3c2198e7e9dbb0d3c1d34ed186ea49326d9d60f1b65162e4e6858b13a13b0681d8f309d371cdc7254e8b8dea4a6c85c4e7fa536483c0ba4e559cfe564490794b49c97153c71a4db399e636ca71cc6b11f32543426a44a5809241da140c4a520ed085e7c993e704920a0410b4df1acba1d426f7c6f70c621cf2275c20f03690fa6ab683e909d614d26e4d19f28de14d26dec41f15b303d426e479180a2148456c40bd81aa02f43c882928dbf353c7048da51c6e1b7c43f4db39dba3a32696ceeb258e34b26cbced91c320c3c7694d6b9c3223346f04d6781d641126b2c6630cba125a6b0c41507e93566688887e9a7f21fc3cf87b71e8d34463d08d05a176586a5e3cf55214a3b7a487c08f121d2eb66b3909f03252dfe6b692811a4d2df668887c096f7108c398855a96df3b942398ee2961f3da495b8eea951338e4782830f1e712446356967129f5235e48888d706f22da246bc911161d092e5bd824a8fd716cc2d886630cba49d23edc7db033118f632a865b0509122607c90fa88cf3c9472a817b1d11118e4588b5a88a3330452541cb8396240a21cd3030d71090601381b11131008e011815f048242a4354855b086e2dba13bc0eb22ed092e8798b7e8483008c0af919d0a6e092c12084512a1209dc21c445184824674125802302be14dca84845124f610e222cd3d325bd1146120802302be5424358919d1b6640542288fa32892333c0bc8f2688a3090474d426d8846096eaa686368483453432e8715037e008a0eac3310751041e5448f668047474412084511d820754120845108c6041c229826d23fe0e348a6865d0e2a467422e940911ae092c230802304b62f1c11f838319fa42245de8f8114ea0d94531425b83aa09042288463020e114c13691ff071a096c2a9855107220e0c22c425b83aa09042288463020e114c13691ff071a4534330919d07220e0c1388453016208fc17d825b022a42bc31c4451848207548ce86b108a242a468288d722965022232c423216d11460ea8023020e090422886b10c7a09dc8ce824b048603bc9428537016a091c11a823f1b6600a404b9433298e40d475c919d068237242b686f30dd60c0c3b183771e2a35646f88d6488a3041c0ea84510aa615448174459847e309417d825a88a315c4120c4650046090422881d5020e03bc1208fdd0dd21aa43f5424188ca07540838023233a14dc35882411b66119c2d08459048640d41a08dbc88cf11942aa426da29209b4a634241820e119401186b116fa0902228c24109721552120c5a10aa9041e23381d5233a1ac408382411fba1ba497588d708ba3412120c10708ce3b0423381d5048236e4942424183aa008c23381070d6218f41204439977a35aa120d19d1b663ab47458ed11ed5041e233802303aa46741208d3f083e041c1258487091210e405a84510aa9041e69f841f03aa119c0118241233a452ca0481070d522eb2083cd3f083e0754233802304821ac426c844f1ac23ae40834d6188ce008c8ce90aa9a7f119c011919d0d6216849648f74975b2eb421c80b488cf42a40ea871524f64674125914d0cba47fc1bb8fd300461ac4232863d08ce024c5e38fa31fde0e0c0ba929b035242240c28bbd1e392f1e39a929b11620d542b092588c7b117488b44679fa646748548d3f23fe0e0c23389d5139e27344e289c90e1e0f6427182bf03b250e2233d1ff0706467485481d524f6008c12583771d5a1ce41d483631e3a37bc7284465a29a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4004950f02ca0e9c1a786b1084601fc31f871f02b2566c33f84e908622c8429a90610bc611a42e1882c8523023c4a74193875a0ff41ef40a18142064a140c1831a65085e85f8de08407161c0ca41b3869a03e69a58570817f06cc4cf40a18f6e1ee43cf90bb014252ac71c8d628143343443f8d0e8013080c00087350e32108c1a686b1017e002422d80a10c7657bc0f494e70bc603e2050c34d0e32000439a800908b61ac495a80a103d2539c24380f9a55e24aa050c0090d623e2495a400980021cd42a787190846002407c934a8013000439a8e4b00021c6439a80092bde024c0f440098e32000439a8e7f0e72083c1f382090c5207b405f843f0846002410b81e907d200a405091fb092e149a10bccff1aea085a004c71900021cd473f8009013207a2004c001041210fc39c85031f1235d400442179abe33d477d8e610502085a07cc1e901260a4205fc0010e6a02fc33f834d08c227a205fc0010e6a392c00080f90cfe1cd41a684550baa1274211861d017e0d4439c87190bee129425e81e90052149e1fa900c897b3f5c6ba44a586c6286c70740f98002108c05f83510c6210fc39a87390a9e1c64281829101f10d4638c8e7e81f303e4004429183d2026471541e9a53605d41a8930081f318743188d7503d23bcc1d3400999fe33d44e889cd094e3a147008d47001238ca05fc0010c62153c05f84bd17c224aa05fc0010c623e2439a854f0e32108c4ee929b00d203e405f817506a21aea002c94b1d2100061a680050d62107c000943d09be157c0ac816520c2523c9fe92c1052208de22a845b087e10b49138471094a1744ad986e1201a121c11b44a58682114e2298e908523107c26f845b091609f41d3421799e62eb45bf4005800a080e2b8834c815b362c005c79f0f6e3fca002c005167a3fbc0058d111f46051c01a800102b25864777843f0a06157c1fd8fcb1f462c3c2c392eb1dca3dac7a58f571af607fc056400b800a00047778b3d161e10fca1e8c750a06002c7d140af82fa333a002d03d000a0d3400080af1f46523c20a8ed10a0640f47f7887f0f4a04fc01a83fb07321184022900d0dc21bb438f92eb04920f2418085271e1e0a2c3bd40af82820d3423080450a062f1c9a58039289209247f7887f0f4a1e7c7ce80df1d4e02bc0fb8ea8815f36cc3b5400580020012004ce391fe5001680a903d0a0650f463a8fa319ea231ca248fef182e34fa000c54f000244ec1a68571000234440578523000200145de843f0e3228c47f7901500123bb46c085231dc603745de94610f1a364474d8ed280130024a308d050f1502be05780010e3214d4372811b87321cf2057d03d069a0004002871914623fbc2a7854d0a060144587813f008a00d40578ee51dda360423b828b081a21fc3d2878f0ef651840f69425202902be09f8045087e00d400480d51ab221fc80a87a51d4e3e047b54009a12a367a002c54f01ce0682000c54f0e3215341a68503000a148c000857114621ac47d192c1087e11540048cf31cee1b646938dcd1d22399c7478e811cf635b40ff847b015a365408d8e1a80133e8c00a81ed0d62359c2388e770db2349c6e68e911cce3a0473d80db1b2a00243c2811b015d02b6024877500ca2014408821681533fcc8cb87b8801301245e440018d6215341a680ad2582001429187191462140c0048fe309aa033c0758471052202a40008d311dc63b7c1018d808153354c7af8f55040636a2000cd03220a07fc0548001028e34346fc8d5d040726d404492e701750006003877900021dac3c6880b017626d46cd40a9800e37f46a282031b3a051c05444539aa638344d68da885231c64b0186f71d361cf2004c6b10a9a0d3405692c10e3228c422a8d03087e0014291854f001237846988ee31dbe3b6c0a3818301b201246968d67002a11c40f685bc80131c6451884551a06148c2a780091aa638347af8f55028e060c02483fd25a207b41488015176a36a2004c45b08aa3c4438c8a31087e4abc00444299a82060c6fc4217875a4acc1ef42039bfa060c6a240099a06148c5fe8009028e3f346dd8d0d1bf237f4491872d075a06bc3c28dd7100e2dca004c1ff0a46441406f854f094a44147268d451e861cb44398785008e002400388071d8a00545b982031d4502b60028523069a1c64518854f0a9a140c2b88d691fde051c01a8b0f087e002c2308453178e02b47728b6f1dda3b8c07085871b2a567a056c43f161e037c0568f6b1ebe161c2398428815b10fc6b481ff0d663d5c02485bd075a1dac3ba8471177a202c40282171f260f7c5b9820d040e23b2005cd691fde051c01a901519ea305c056800b1dca2dbc2c38b7c815b3dac7af8587103d002e0ff86b3094a3d5a002c34d0e3228c42a686b10a0600147d18e13258215c422a86d9008a349c6e68e911cce39ec09f887f03fe036c7d540059d160d34358857108b61154788854d25821c64518854f0a0600140058141008a37846988eed1dbe21fc06c818308121e946b5808d1dfe0b4c74b81f5060a3ac2005c54d0e3228c42a7850301be050421f86b12582002c6a98e0d03063952005c0df0282011435892c108aa340c21f81ff0e821e1c6868df908121dd43b590bb0f3e04c400580ac8f0f0504022887f03061e94a528d408e83037c0a086b1258210fc22a87411caa) (ReplayFast.packedGroup 6 0x18fe1bc80a915050db6069836c85e30bc4555415182a21fba2f8d1ed0dda3e7a2ecc2b103a9175625b89fc8ba3106420983b88b871b141d443358eaa41f434a869715e10026113800881670cd405945bd81022e022dcce8d1eda16147b945b783fe1dea2c8c1052ce9162e565811915050d361a68a4687bf06a427483de8a4f046452544cf8cb2197c36644cd97662e7a245c48b158d12be7058d5103063a3a1a4c2bf0691122e6e98a0288a71c048034297852e037c3ed43e99aba09846ed43e7802a1d321a6c119140d0cce7ae8f770bb23b32180c6a12d39077634f849a802b108c20f86ce80130774143400586e2002438c80050dc60c0439e86350376197433286570a9e44b415886cd002a0a1c89d8389074d0c0639c90a680130dc4002865d20d20014004812285530c04571873c8547012c0288492820f0a8c1548084800b0014496810685c73ce473a85871e610b4633d962a81670ccc04240218c3a3cf2002c005004215c4b1e4021800a414489e87190a9a4d2c8ce958b255e149a002c3710042001405985712ca502ce00280210ae20d3438c81bf0a9e000431596030e7219f488483630e963ba47a88e091e062274171814903fa422c3eb85f711d629f463b933310f2033c655402186ea001433d9109069a1c642a7854d06c602cc36789251ffe59044f984cf0d0a0f9c39b833711b2511c01082d126010f9e1f387190a6e1cf437b849d07d22c0c229848b15fa19cc9a682c28917086c2458b27057e2d02245c2bd10ea1fdc3f186d5201e4d2c0db94ed04a9114e53e8b1116b22b6c08e82bb03b2448444e889b211620a43f188890a0216e436a43e98e96225444f8f7d0ee216440c783a706ee4e021f3c7d7139102ce002854f125a02ca1a6c37106ea1c6400281bf0a9e15341b1834d07ce15c4245853707d2114a245c67d0d9e3ffc364913b0d3e12bc8f5807b1a0e0954ac583cb21c60744232c027196d0fa633e91090bee18ac39c8465099a122c1f48b1b141e2cd21f4c11d07d2377a266c67d0d420a74836448b95d6283c58343e987d20ddc1318d711aad119631586350bee31dc4d78a0f12e9114e5a38b150a2e047444d88290a020eec1e0894087cf0d8c2a6854f000a0f9c1a643e98f5e19cc55f43e78cfa1c641f3892d01661b3c7ff964121ca133c46c80851bde327c1f48b3515aa19cc10d83790ff90fa608e934b201e53b4aec884a87cf19f438c896b162a02cc3678fff2c82133c9a5900f11b20214a768def04aa2d940db9121193e226c3f186d4869b19f42a7854d140e27f41f3834d142902ce33e862b18ee133c059954723f61984a0f825487cf442452085a90cee1d3c44a83e70d92439434f89ed2cd6287a1f3c5f70c56283c51d434d91ba1c641a686cf21ca133c4f688d9010a37bc5f88a3a869b23743158c771476133c339906d17de27b2004c37500020022002c37100090a8615d9236800b0dd400080050013493400483630fad097e3f1923680132c4c501811d0372382a002cac90003000400486b106c60e5c1cd88b704be0014674425f8b5e16c43588c5f173e3364731858719d9001635885b1116e119429b849d083e4b049fe85af0b62097c4cb800485031334709426d850237920f7d11304dd07a60258fda83cb17c45ba411b8cde216a050c30f1bc900260049637000200240f280a1072e0e346b8842d1f1253cc04c82a10d5a09bc248867f0a422d340f4854f0df9028600481e515d200042388b211f1201542498243289247ec02885230a420fa42db850300020e6c1c6843f19e20e5c67f80a1000e1ac411e810707ce11947e58fd508a638542068897023640e43bb8e5d0f9207ba083c54d0a9e3092004c00903ca15c40834009800200248a895ee8237161c70581831aa100260f280090836000412191fb086208ca050c0a116fd0026000838d07360e5c0f283630a064d9c08d95ef2892090c136825d00120d342a7892d05490d367e584a715422a7c337868926e61c046618587260a0b9e1878e6a84db00041c6936706c609b45508c7f149d09b6000839b071a4d9c0f295ef2892090c29b8bbd00a230942a78fcb094e393c2c5411b8236000211bc66f29a21d220f2c1e500021ac420f8951073609b403f815f0a9e3e6412186b1258a2544216845b164218fc11b848b29a909b620f855f0002107c0f28719201a014461241e58002107c08dc159009a3092054ccc106fe292a000c34d00021ba40f28cb9083e09b435892c1215a01842d785b10dc60d8c29b95ef015233bc5f68b4908120b9c4a5811b18bd0b9e61980451836004c0308039221a060c83b40a98d6232e420f92c10cba198c60084fd25f6126c21f8dbd17da317c0548c1a84db28c49fe425f8b5e16c43588a39173d07963588001237a1b8c32b85b104da1c8c4d38423218e35bc2d7865d21d2304c17386e90cca1bc4af7944920d21aec63a8255074e1124009838904ba325c65290dd0fd906ce6c9825f04c635e2004ce01199a329c7194001869a002400081632a1e06cc38c87350ae213a4218920f18ea07a4ac5868303ca4a747cd44bd861e3b62252cdf51a7a05f4724435192aa3782004c34d0d62000400495ef06a2108ca1e950f2b364a145f1824900fe056433f85d5047618fc37086e515ea4b821efcf8313c90d461a685712bde)) (q (ReplayFast.packedGroup 6 0x2f9c62b42258f0e3ca2013c027003a00941128c689a170d046864cdf805248924b5c96b1a16337c6e64d638102020c19d4d45896e35145664d5b958e48b41d84d5988ba47aa6abc6cf259e1b326a7d43d18e9352e1b5836914bd35161be836b14bd350600080229a7f03cc0294d0d9aa63a440bc8e5a933f34344cf46db94b22b0436d8a7e9a7303b4b144d3595262a44697c4a314e53336293837f0b1525661a087dd958e2b242518a7e8fb327c453647bf8e02494c395429385261f643ee87a30f7e33348868198928b256443f89449a5b2b1c17a870120cd3496a9484d8905b20b47324ccb99963d92083c6a1020e4b3268fd0911af910a62148e7a9a3300d401c8df89a2b3f1c9e3924d025602046004d0f862e3ada686cd0d2bf23902686c17b030e3462136cd0d04da090c778426d84da39aa686ce6b030a379248fd45916f2247c9f34b9fa9da341a0e4cb9f21ba0722685d09302fe3902683c46d1a0b440c69381891b99340620983d299ef090c6084cf59a92060c7014cdf82f636ea666ce1310fe3732665c6b31ee1331e7048e5702fe3ca2640cc811dc9330e7f7887f207932de24386ae99570ac41d34ca79bea34f40c48f0c992f06cc76c8eb104ca3602496c92d176932067718d811dbe3ad47214c7f8cb643e263ec69f1f6a1b3263bc3d31f95316620084071e8530ae72981791a912dce0778b732ae930862f59156982b1e8c03b4313840e0c4a04ac0f101293006274852d0a5e1c7c4484241a3064a4c1204bfd8a5a14bc38f83f4900f31f4403482d9bba060c697424f8cc620b211dc23b049e19a25b0c03118562d825fdc6e10dca14ba5f8c47724c51476290851c900f3cfc40381451b552f265f88bc91ec610247a24bf1881610142068f4c97d34a4c801901a9793101c2078f4896fb2df47364bb58a9e153404245bb8c4e16ea5d6d40718992e0674c8dcf05ae378a5bfc1ab04812df66f581831a692b7e08c8ade8a8b102c2a243b7880e035606a83b696eb3c842858e2696e708d49704b6f82ca155a5b3c41329c921ee350821f053e21ea5b2c573094e45fa5acc5ff260e409c78a4b478bee3c5259ac5f7068d0d2610d836906912c9ea8c8fc896470da46404b1b8e02480a566c36b06d22b3258acc0b07410f2637b862f07912c3e28385111c4921ee34192e104ad1f9e94286d91b72168a18dc1d906fe1a3c2d482bb0e162c3c43d94390fce144418d4b1189c64642220c71308812c3e34b837f0576479c6654b078cee3bda574c5a715d12c0e9e3928509e9267e7398d3b02f2391a27ac4f5133e11b257ecb3d18212bd66a78f2903123822314cc250751077e0ef86292ad52bc61ba8c2503a92bae2718ae9857a3e3a56ed24517352b6e0428c0b0c4911ae33d8add226a10c42b784cb09de11ac2cd956d00e208fc96c49af86d226ba56acf191e2e142471040218776008251dc3772a3528ce0d491f7230a07542a98c249463069c810425f86461d2412f889a9443463cac94a1b8eda1d2a50bc3a7083a1d0a437c86f2afd185615d86148a0b56b41848504941b21bc35a49f58d4a55aa4f9c6ed0e7d207606b881d24c527b67918e290a123caa4f4c5f71b312776271929e937b1d2444d87e3054126be369903e935b4dac3a5499f831226f24cbc713057e21f24bad3f5189925b6350829f2a8925ae6f98e7302ee391a4aed0811ccd25561b48748929f05040cc494b8e660e9a4a0cc59182a060c5f4492b9a2a35dc68f81771a01249e6ad8e589247248c66f47778eee3ca2491cd391a4a0614685490f999e3e8c0bc901491db06a417f86ed0e79237608a8566918f38b477a889786223b0a444c41f1a9921e67608ed890e7108c6a640af9fde02bc80a484b9e6e38dc1878f02905b196432f84312ae9207e04490cc900f31f479f8dc6893f07cc0fe8eb08767023c06b83b3121e127ca11461d810201e426e45418a8214e459145278a4e296a1e9c3d30c391fbe6db821f25b50f4e66383d28c3b331c74345d3883255a225dc08b011e33da233c4912a0a124a231c4bb0d3e51749d943d39d1e160c74243b381a2243c9bc9262873f0224610403b8b7200ec7b98bfb02e605c4a9e8807006210dc16685651f961bac4e8839f23da4f1a1cfcf9f2aee299a160c22321a9073e1c0829b22c20e7c1288dad1a4636dc0d7403b8b7200ec16095a9204a073c51942c18b7200ec23389d0853b141c2008544839f28842bc8a1680770a74a9e85b91f961c8c23182d306620f4c0e7803b100e10dc2b286f309e24c241d98f9f02ea3afc944809912ba0b044cd41cf8bda45540e795890c3a18bc623957d04a2006c73e85d312a100eea9e87ef08621a0c01d8e7c8fdf3a247928d4b1e02061c06c896d145a26cc50644638b721fbc40384370aca13c49e384628fdf16e43f78f24853b16e47e5867d056259a41d4910906720e244f986a120da0a7463b4807995e2ada3fed0c324c5118e23189d08fdf27d41b4836b1621046e1b4811a87a722c408881051f3e3f2a1e8c3d307a2020ca0e47ed9cd238441888e5e8fb73db471b850b1eb51ed61b48adf06fe2d9a3c1c0d90f051e1e74681871a9d1dde74681851c110bd617a8ac68e9b27141bf89da8e8319fc56444b7896e0da458a472da39a27ec1b38a028db303c494246bb80fa249a33fc37b14fd) (q (ReplayFast.packedGroup 6 0x1d7c29b801306e234b2129c0130cba16bc32b85b10d9a18da0f4c0130b5e16c431b8a428287168c0a1951d1931050e0f485a302861bc474a940f073a0bfa0f4c5a318c232620a1c399073601ca03ac0130cba195c86f4073802619742d786570b621b3431b8cbc802701d40a18073003e4b7c00986f10b5e07a47cf8961117d01ce14a814311aa058c0f480f5083e021403a86570dd21994371807304a61cf214acc3911aa050c37486e3052a0bb44af873c85db23540a18595052a058c374865d0cae1b8c39e86cd218e068214ac143073a1ce432e86570d8e004c03083bb0b5e32e451b8331176e25ea0f4c143073a0a520a1c07505da050c37881e905fa08fc33290d5116d07a61768143116e01d49ff9194828723540a18ce905da16d403a86f107fa0c0c11f85b1274a195c37188d504221ce40b2801300c20eec374866303d2473c244846883d30bb42da85b1274a084446a873902ca004c37486e303d203dc244c073169a12220f4c1e90ae112262d88c0511a507a646a82ed00ea1bc41fe8303047e1b8c0b286e90aa207a21fec8d50e7201d417693ff002601841dd86f10b5e0e4490f8cb312f627da16eccb318360b7463942ed80ea0ea414ac33100ea195c33291a480eb01d461c40b3a8923262002c549000901d637486e3052a01d405986e90dc60a5439e8ae311aa01d42c986650cae2f0c12a4075852a1ba437180750e790aa61e08aba80eb235414a842305da01841dd86630cae090c234807500c20eec331865704864d7a0f4c1e9055101d645b88d5002601842d7855300ea302a176c8d50cba16bc32b85b10d9a41d4176800519510bb646a865d0cae1b348638c13134e326421185490fd615bc94284888553018462f8cd919da2fe45f68405088653c214ac8d519320a541cb94ed0e7205760ae82998cca195c12a429591aa1ce40ae801300c20eec32e86630b5e195c2d885b50b661b1c14c8005052a49ac1548a35146e301465c955d1616090ca7d846916d63362154c06121ea31ca14cc8d50e72197432b86c702ba0594009806107761ba42d785b10b661b8c2a485510ebe49ac3f5812319da0a6465c81e9177a25ec50c4299944e15e450e42958e7205740098061077616bc4bd8a2c83774fac12c415d80c20eec37486ef0b5e1b8c10682ed1a4101d646883c11191004e46a801302c6057490d815d11aa004c03a8d111d2901d646a801302ba001444488d502ba001400986e90dc601d4439873c80eb1974009865711aa05741cd86cd000a16c42d9926b0b6a1ce49d28cb9180a2b02009c8d5002601d40dd9449175906ee03a86f103760a5411f9030852b01d40ea41bb91aa4934009407591aa004c0af8075083e05740028556802723540dd8013189a01d44ba94ed083e057432e86f11f324afc14a830305fe08fc4dc8652852b004c6b541bb802601d44ba88d5083e057437486e3175e32a45b78c0901672fd439e401391aa057403a841f000a02cc5b78be70492308c64880610b6216cc9358cc907fa155c0ac93cf002604f403080391e3a1ac40dd89c3223902ce14a8941179e01d432e914d024616c42d988d502ba0014935841f0dd2198c37886e3195e126c025827701d60a6405982a885331ba432b86e311b22e1c9e0873c852b05745e1807482870cc4926407582861ba437180750e7a0cc45ea414380c20eec03a8cbf11aa057401c86e90dde199432b85b10b662ffc00283ed0a9a153c62689750892004c29a83f51aca50240728f9304ba0a640f68e792896307c106814320664e7c14a4bff91aa057432e914d190e048a03ac0750dd21bbc37886e31b162b5a03ac8d50cba4534091815d00ea31344a080050fd632ba03ac8d50cba453409184230e72057437486ef0de21b8c643800507da153c4ba82ff00ea024c9e08bfe990f1fac61accaf19d92f5692688d493872f5464348d5a222017c19893aa8567117407893ed11a9057637486ef0de21b8c15989c3186a0acc37485af0b621b8c39d873f216a08540ae916b0a52313a61acc350b45321e8a98c868567198c37785650566017c2ca89410dd219743af81230a92164c3f58657179e31342fe8d7d0d8e262c0c18cb89afb15442a987390912302c45b44898b26165432e86650cae4b34863914f091130d61598d7c9387512456b47c58f8a201400842b38cc61bbc2b286ef226a270c2a48c990dd219743af81230b261fac942884500f60acc7f0898b19d9270e64c809300c20eec37486630dc630d46c980ed2cf6381c4e1873a9b27167c61acc99186a31862b7967a986b3264a7685a2983f011c0228c1e97ff197433286570d9a431c44c497592ea4fd461a817f17fd2f560fb81f118c12eb6a038bad17aa060461a4d8b8dd21b8ca2495850e7d35f637186e90e7e0e641ce8e949aef0e4c1ac4d71821622c2294c01f0a51312e6b88a9e977305741968bb89847090c5f34c1d80de01b44c8418398be306c0c1824317d9050e6118c4b02863072611c141029a308a294c06b02490c0629483008bcf179c31b4d75a06e0c3c6874d7194ea128c5504c2b98563a1a2c8c6610cb616424f3c9e714fd35ae32e919505624f043294d698446177a24fc49f1d49359e69182511b5a1fd40e84d0d87061bb490f4c698e0e1c345654c5796be29c2626d3e317aa31340c48bfe97cf) (ReplayFast.packedGroup 6 0x28263378642807f2cf44b0832d007d28163a191f721d927e6196832f189d27de196832f1a55075e53a8369152a29d40eb8a4e93cf279c2ae49f38576298a4e1ca6b13c629224deca751373046454f49a7a09e29624a9c68912a526664358a64932b263c3a3499187221d0a4c7c66f0cee284a4c3c7d5182d259e4c38b9b205a262c4b38a8693134c1c8a28a8e930f47bc54a4985894629da4c0c36b14da25ee5388b5f2a3519fe33f855c8c732a4c5568a710cee2c4221dc40b127d04a6014802f087618e2040c129025600b40404975904612ca4b1c4372b39020604083ca92c30dbc4d54941a05a273246ac36f1b89234e4648aca917f22fc56548d19522283c55e48c9955a2a4c538811d14423e1245fc53b155922de14790b08f63328c3d8869714ad22961bf8a509147128c5a24505a60e226c42086870bfe14149a141efa0f2003c07481ee91130dec50246e993b2275498390490dd2226a439c753158e045c5479145113620a4ac98aa91a2a1f7483289f890331a1cb4146658b162b1433291e303b229723f5ca9315962ab451091448f8b1dd4a8d91e308d11e4604c92e28ee71dcc8f18775260e22545108f7d17051dd65a1951a8ee74c1c44a8f7d0ee628841784773955640b454f46f19522564c54346ef8cc62522374cb4b13a91b8e983889b1082273c4ca89c68d971c043a081190372482c5a245b1951e29b43ec85b0893329c424c836b1379199656593431589198e42e8b4b14f9078638f81e118aa266232ec1ff273d195e21b95dc8bf3272c4e989d50bf2283a2e9ca65150e23e40528aa48b6b3ab42d9ccf712d516c615d811d06d62c1a2d7cb8b09422e722aecaa9171a29fa27ecb8d150513b68139598899b33346349020893329c41918aca89132a442508a9e88ff1c0440c446986f62a02231ca6310d62a7a226c7010e162aaa224c7dd0b1631a4666962487db273c4eb870b2c490f0e0078561241d0ed6344869514390e7e37389f285bb0b744e54345a702229c3b691451412282c2768a10863358943b3870b154d0bb61e0805a85bb274c4eb8619139908ee007823a85832ee49d5429988c61b3a14ac581078509660bb88a284a7044486240b3857602ca11ecc8b114907a618e8d1e81a303441cf41cf86e2073a039c4e900e5004e2a6801283bf0dc416041c98d4e077a0ddc44d0ba5060e12e847e8087010c757415d8e26258a0a1c2c716ed048e5fd8d2881670dfc18c40758c7a2622039c3b50f210186200849880bf10246ca401397f63312007c6630dde1594007805f0dde1ba40308595002601bc1f692b880bf003c02f807280c3003c5f98013183a0144027804d0b620182039c013183a0144027804d0dd21bbc2d785b107da15745c8898f130226144c385fb19d631ea02fc013001e3074028804f009a1ba437785b107da017c2c980619722425a02fc00f0dde1ba41f6806b00de004c2ad85a2801f0184007805f1a7e048c0398075001e017c009815d028606ec059415d8cba195c234412380c20e6c030839700e601d402f801301674f242448ab480e701d4030805f002619743318bf523ba105c24886e90dde14ac32e875f186a048a030c00f00c2056c0394075801e017c00986e90dde15549fe8415167a14d2039c1c9001d0186176800f00be004c32e86570d920a5462f8bc519da33bc67285851765003e039800f00c20e741a2839b04b101ce0078061047e050c1cd80730cba195c36381e880e7003c030805f0026416c8ee406180c2199432b825700c2050c03986570cba1b2c65c80b319da32cc1b481b880e7050c1294061801e017c03980750026018401c86e90cba1bbc37886570dc61d7c05986c902ba048c6768bbf183633bc5f68ca508122d245d980db02fa05242bb857518862c3464280470ef21dec3c687a528c221fc5fc84fd186501d600780730026094c80b820f053101ce02f839901da050c63a8072801f017c16e8449001e31342da8075047a060c1a28258847b004c266400f85ba08f42d9844918e6317c60d8ca5001e2fb22dac013240e2fd49db8fca8b670e5c16e44cd9f9612266768c5f0b0a3392234c6c70529112602f82dd02860ac414a43fd8f8a1dd216ec2ed00be0b745e18faf01650bb6009805f05ba405c107814305310b7632e86570d9a0a5600984cd19da33642c38c5e83d333bc009806107761bc42d785b112f60c0c16e8b32830703dc20f8c408167004c32e86570d92290a02fc1e9056202cc0c1805e83d3004c059805f0306195c32e86c909a2264403f81c98cc61bbc944856c830715bc2c9865d0cc61bbc59e93cb0ada2e643b99289093616b202fc05f0165050e37486ef0de21b8ca768ad680bf164c02f40b3828602cc0e4865d02861654009865703d2481c3638183189a290a0c1c013240e165432e86570d8e004c0c18a4283d3072432e81430b2a195c9668faf03d107260a180b30286195c14a865d00261bc4176823f240e0c0c36381c902860a54176823f0de20c0c00990f085db050c14a85950dd219743af8657259a0ea400985b10b5e18dc65c85b5274a0bb42b7844900261ba432e86ef0b66516494287e71aca01f40f242ed80261994378835f12ea122a14ac1431da2090c0a1865d0cae4b3414a801304920dd40e44295863a050c1298cb90cba195c96683630dd2)))) (q (q (ReplayFast.packedGroup 6 0x1b0c11e42c3858604a41f983cb090e40447b78f051d1e3d747a98c590d8a012401c893f1dd5121e5558449150211a45c6444986e23192161d4ed0586404425786c50d821af40828a4117590b0e0b48a910cee0b0c0ef8a8085bb29041b786bf0d86309c1d14293807e168c01384cb0b162b2c1498c6504fa0d8c4644293a9da077a13ec36f18c908f62b18bb7160503c659e80f0834f112431c403f804e168c26584c109a2134c46c8c3b047a53043a194cb07f21b1436086bd0c564cbc13e8b4f007e199c0ef83892caa242c12a40979456573c503403f8ada2ee41dc9055013e16440b340278ade025c2d181a7052600fc68a898f0e8e22547be889b108222744278817093a009c16e83b50e1a1d5c3aa83770e9a3d041da849d067a31c40dc817102e6190c37485f703c10b7650a8a1f13fa291ca6989a109ee13cc60c932c804f263c274849d26aa009c27493550e8e22547be86e90c1d00fe4c78747112a3df444d84e9093a06a401f82dd076a1c343ab87551b822794243833d0dd206e2243c70d076a1d5c24586ef11110b76013834d0e3e269201fc98f0e8e22547be889d109e13a424e843726aa3e54013849d13ee00fc2458689090d0a4e04b81a70b46579414985ad168a1bdc16e4293abca13a49aa847f1f29069e04b85a3052613a40d384b70c62345407894ed0b5a44942d886110a5a2fec29790eb082651bc38f84d907ea0d0403d802f28f25592318c5ad0c6253b494483751a0d18c60d484e918a615b44f286590cce197c241809515fa14b225bc293034e025c27485a3097e130c7ca94ed096e2c0c68a8d050e9622547be84e926aa18c4307c60f158d18c627493550e1a1d2c44e884f1f2a12743378689046e5894321828f06ee0e9c1b8958b079645cc5fd89ff12b1183e25181b920fa2b0225bc4e91f2a10dc24e803f13ee12dc3658ac6896f19bc3449307113a22544278f7d090f1ae445b952088ff042c892917121a1112655f83c115250a4e5648097034e0a4c24c40f1982215b407896068527162c27489a50e3e19920d3c0970b46324caf28413167a069c2d688db224a30420d3c5a3034e025a01fc4c3097e27dc163803f06de290417e852d090e08c20d3cc930826579427484c326aa3e5446c90d12249025e2b781a7012e263c2d182930e8e227444d8895109e3df44eb884108fe127434490210d720ddc14783a7063a273cab189d88527275c4c7849d139e265444e8895109e3df432185f712821d0c25f84c311b1069e4ed8097896e168c24e8449012e183c344866f089a0a4c0d393072a421d5444e889b06ee213c3f186b908c60a3c2bc83a506e20bc2307caa9158e262c8a04293889a1f143788773063a262444e889b112a205c41488411efa259c27b872a812f168c2c085ad0c1e04ac04b898b163229b204bc5ad025618443a18293182203c405a809719a10a4e18e86110d1216b409c849d29da18c468384af1a0a43ac1cb838b0e9608dc0ff8cf3203e226c3f1867f0af20dfc149467f8542298a308c66f093a17dc210864311b621c46828a1a8c1f16b4198874308422bc2224c5a3096e183c22686111f2a1b94375867f0b622c440d38c1112d616cc810945906c60ddc1b891d9089119fe226849d13ee1bc4ac1867e8de319bc3448989113a22544278f7d0d7222dc8104611889a168c24e94ed20aa18449e385b1260e12bc68282810d12226cb1282370fc621041bb828f074e0c7437882a114dd1bc639585091331184682a84c3093a16044fb8611095e0a044b082f10a1233d47434611822e4a240828873027a1e4433786890f8a001c4c4889d1136205c42788290c861ae437885f703fe1844adb93a722b5183e2d184c3097e12dc46c94cb1f2a12fc26188d90e8617dc24e90550c1e266c502866f0c86352c50d88708c1f19fc82a8a04896f12dc307463181d6453a307c58b117e2b243f584991d0e0dbc0c28f22896f168c25b8631155a2a0c5498b8d0cee0ddc3078a1690cb0e2c4404631952619dc3078743083a0dc41d4460f863a0cc49398a70896f168c26184b70b16183c632836306de234a307d4ed0c1e2c0c1b188d28c1f0dbc45f860e896f130c25f88d929963e5425f84c311b21d0c82a8a05155a266c9e384b7193e059c69585bb0c621c4c4998bc10e9e219444d499b897e130c46c8a050e860e7c8fb899b02ce250c695499bab164a24ac4899a940b1d0c50293c702ce30f4520cedd0751009e50a8a45148e3814520400f801e009a5dcc00f25a9025600780948b23003c2c8487b801e21ea5dbc00f2c151476007851c96e7003c5b94bb3801e41325d6c00f2ce92e76007920e9733003c977427d801e09f2119c00f046508e600782389723003c6bf4275801e09d25bbc00f19f9245600789148453003c1144231801e08c23e1c00f0f8523a600788e8837f003c0df4b4f801e2d3a5b5c00f29a92d260079300968b003c71a4b33801e3e2a02bc00f00ad2c4600795aa961b003cb104b0b801e539a583c00f1fd52b8e00792e895af003c89b4a43801e54ba51bc00f20ad28d60079022945b003c67c49a5801e2692242c00f090909be007826e9443003c94d4279801e09e2174c00f05d12876007949c9433003c9754a13801e4bd2508c00f25f1283e00792e09417003c7f64669801e19a237ac00f0de9) (ReplayFast.packedGroup 6 0x45c1b7827d0fce13d20ccc02903d6164c29b91d1012e15bc0cc87530e1a0bc43ee8f41260e226c44a88411efa40b4266952118961ab4234896300aa0164a2c872b02be0c3c14041998b1642cc011914b13cd00a62b78199270e00a4549802903d606649c3856f0a6e025c4ed8aad09c60c640d4836f04fa25c4a2481b712c225a40b29473157e547cb304029812e07ac68b8199034e15bc29b91d10e1a00a40e08a4d150e347434b84e30f7e221484789a106120c7415c830b14c2385c1b7929305f9070668b81a70e1a14dc8a2889b112a21047be87270e5617dc18e8b83228a22547be889b0fc620a45b8902d2b26045c4b08441091a118c4e64029812e15bc548809703d6345c0cc81a70ade00a41b18c650fce077a014c6771b7215bc2c9874f038200a405a81de838322547be889b10522d0c29b8aab236622e41e08a9f157a256c99c926a834f0a9c8f18381201506662b786b103d6164c8e880970b0203c4ac881c10ea61c340d38ccd071238b479c8e751e623cbc0a080e1080a066417887bd0af225d20d3c537054e41b40d386cf0cd617dc9b641c18b16164c0e041a7854e41b436786790bee51cc1d4836311a1025e0f58097063615442a981a70ade094c337854900460aa41a28a2b164a0dac08e82bb1dee0c741b88628868b008c4ed84e3063614dc18cca93063229c218dc33104fa51244b04319acc6145a154c549004614dc3449307113622544148f7d1706138c38584fb0eae0ddc3a688d5023a2d7a129c3f903d6025c9ad833d0aa615442a4856f0372069c1298cd51591094e5648aa90a6e2a3c129871709c61c3433b82a90c921a1434b882b138a2c14a67844b15a50aa6271870d0eba22a4414883109f24634154425389c61c3449e875d14b22b04454831b105229b427d83310393045c4b041a787020a9463883a512960e9c39b83c2812f0fe40f581a7233a1c5c2a985510a920c64129809706ee1d3415281c90d4e0e9c60792190e7203042f780f107e5025e04b951b15e21752129caf104a50c660f581a7233a0c641a2837707da02a6054845106f22a0a1f6c5530aa2164c15281c90d4e0e9c60787392432039425f4345863207ac2a481a7233a0d1427e8aac868b5484453876d0e920d8c5198d4a86330fe40f581a7233a152418c41a783d6154c2a88c25034d0c663a0855c834f15bc0d340979652025a129ca451406289c3968af8834f0fe40f585530aa21524078959124d62bc40d383630e5a0ea41d280230e720ddc79e951b0891069e2a48593034e1c547e8802304a627ac4c789fb17de280a129c1a7004647fc1bb855c834f49341a281a7086e124c4b1849114320e2432a866104ae252c1d387390e6e3cf4129892b08920c644eb434586ee1d041d2894b074e1ce439b8f3d04a63ab42fc41a7a49a069c37b8f3d237617dc39c87310752094c1248c11012e0ed41a241a787da069c2ae83ec84a7094c59941a79652069a1f6c3ed012d12fe4879449182d12de0fd8e9e8893069c4ed43f983d6154c2a8859318161b4439c83a906e20fe2220ca69023a274a1fcc1eb0aa6154460585930da21ce489683a712da0e221fbc67d14150d260ec8ec885d72fac429803085bb19e4246861b221618b461f42c392da290c891909c813b027433442c194e6046454842b3973e25aa11ec4e3088107ae01385a302ce07ac11e84cb09824cdc8ce914b13aa27244e789cd139627142d48691043619dc213886713c508f60f58167004e452c8ce823d13aa275c4ec94ad138908f68f8908913ad07ae75c802683af2b545878b7482cf15bc11e85a3004e46748a581d702ce2e4c0f582b309a61a7482c8b4f06ee149c17882c10a7630aa159c9e70a4e0bc45918292848b42144aa41eb870609120b3c5a3004e075c11e914b0ade4674a7685631d720acc26893370d3a41641fc905505e2149c1bb846503d605a416082c305d619a42c882dd02cd0bae3358679227e29f4539878114f50b0e268928918160b0c16ec9f90716352c29d8b7c8587201c35885810a761fb470e829710590b0654f8a81135e2a42159ceb902d2452c8ce85ad224a2f444f3852705e219bc1a4829394fa141454041d78b4608f4013856f225a1c548a691f123fe16b432f812b03ae15b437294cb05261cea0ebc56f23fe0acc1c1914d0caa44b42d691f10e2a452c8ce816929da158489290a113ce352c33781d70e9e227444d908b0fc60b0426c84210b9a0b0a160cd4b02d201f403d82c10c760b0e2e9874313860c7415042c18dee242451082eb1a450ace20e899085270acc432423d8b46009c25f84c30efe514489e919d22960e0c8bb80f107ee2bba078d58b025100fe15890f6804f00fc2d1802709a603c4274823d058215b41278292858308f4a76829383be3d02078c5a3004e00fc26584e909a20a4c0788c008527168c013803f09821344a76856303be562c521838905620e9c1d2917304a614b45fd89e507e908f626084d109a62364a608c3719261d0c1fa86c51482562a01fc5a3004e130401f823d139e276c4e689d90a7615e47b7423d852600fc2d1802709821344269823d05820b0c493896b06e20b72161d4ed095e077c16e423d852600fc2d180270996130426884d30b020b0c16e823d0891121e3f1899885bb0bc42bc8c4a847b158c52082dd0d7e)) (q (ReplayFast.packedGroup 6 0x1c6c0828b08ee144c721808f103a02ec21f878d28e2009496f8de1098600d40a58ed302fe3b541248dd50ef1144eb3d95291911143e0088e19009a14dc0f5806106a2050608591be80c3145c008c0111dd2018477285931dd63b9c28481eb063223ea030c14100c20044774852903d505060a08d8100c20044733944902be3bac721847724e2140c2888ee3283606fc20a8059005a50c20a0ca19009601840088ee91a620504287895c8283012c03080111cce038424e81410b0206543dc90bb0a2651a40558edf087e51bc7718eeb0b46230ca248e428a270044774808b1c86143ea2481ea80c3004473380e11dd205042c08c951bc203f40308d31042e06543db87b90f3e42ec3cb93d1023e138c38982bb0efa209c4e08d81009607ac29b940d09f101866f080111cce03842c08c9500c23b9c775854d292620340bb87b721a6230c3c4850f0a263b8c15d84150efa209c27c8f7903da0c7c76981651f2616422a6ca1900223bac721854d0a26143c73380e10282160464a8d8108ee16740ca87b70f721e243e68797118a047c8da88a7209e15f22cec0111dd615342888ee30a06399c24e81851daa0dc42aed58b0332516a2a6c0111cce03840a08581290221fa030c011093a14dc2d140118a9a3b942ae8e4302023ba42ca8eeb1dce142403b87a10f4a42ec3c780111bc2336c0308d3128ee1184048946f1a35018606e817d2801004677485951dce3bac284855d1c86040403b87a50f1e16042a68ee502b614a40088d3101ba0184073859197e23602030c40b028a011428480770f3e17040f687a5104624742c884431dbe10447bd8ee31dda11cc30280608b2307b4a1f84b51dc6184c5f08eec80233ba42ca8ee70b02157472181011dd614242a68ee50816056c09581a914264b7c01280770f4a203c41187a1100a1e9c3e4891d0e4651c4a3b843f1dbe462c57b94571b023b8c48f85e71dda44cc00882f31d2d1576774951d1bc2157476f854d1dca16042ca8eeb1dce142420585911b020a2c498887f1dc61e94a378823087e2bda2c8ceeb2a3a37847728a19271a52dc698847101ba164421f946f12c51646205850901fa12c42c4cc15104115761dd951d19b61654774454f9b0211dc775454d8b2e3ba2298cefd0f6d145e59e8e188a0b10fc221926f1dbd13f659e8a19042d13ee0a081471c322cf46f044f59dca390ca768ee889e750248918a42801f4fec9608d590cfa003a261cde109e6130c72144f382c203b4b3d8ee9099b15bc0d044c382fe0e6476a44bf842a2f8224ccd511a4e16146a444758d1a17fc50696888893076452d4349833e067404242118a921c6423a90e70dca2f2c3a182110d9e134426988d8842311242a484750e86084438c90e70dca2f2c19c81eb189e0d22224c549089111d62a486210c6611d464995e5112212fc085849885db2a841768abe897f152425f86330c6a1884579859f18921d1225fc4c10b3512668df81ea88eb152429844498632322a1e1c7150d3a43bc118834a80b7016c4a384f71b410d263a1839d0b490a0684d856682db023c07e87b70f721e243cf87ab0f2e505c43f816d023e1c4c57542719fae06ac80295d684630a3c1bb8395070a0e341c883c107860afc15882af055609c438a90a904622ed439f874323e21bdc14083f9131a19bc1a4836717de44ac529428194b229b455d821b06ce2d02118c377070a0e341c883c1078609c4854871505560abc15882bf08922a7452c8aa90e26138c23a8c0f2b9e0d9c53681a904a61cf42fb828115821a8c426823088eb1c5439f91f10dee29b423a8aba889309c41c8802323e20ddc1c283c3051e19bc1a483670f5e222a1a4ca490d1a1122138c2b107860e141c1837704e20d2489e802317b50d26293828f137212fc34c821b03b2099c3e887cf10b23e444f1886905e205a45c9427187860e141c1852704360f041ca828f06ee4674138848d0e221a4c0ec849904ce17dc3e8885907f217841ea83492b76237a25fd19d0919126634981d920310d26aca8349091b046456142318e2a06a439e84230aae057c11882fa88eb0d9c57444698d5220247cb446395be2b1a224c94d0e8511062a480228787110415883c307820e441c6838507060e5415782ab0892303c1fc444985560abc38a8463176a44f439f8743131a1bdc2fb844916ba2c4c5b1858922560b5c62e44498bee0a3c2244463851e29fc01187430bee1126525868d2051110615883c30e2a0f041c88383035247c439e8213055e2ed40118a7e87870ac41c2838307850fe60f5859e87872a041e18a7e84a7081412943c3851e292c33783c310de5a221f6c24716e50f0e8ce8a7c87830e0c47583c106d222d21e0c385051e23845cb8815120d0d166fd8b9886371c645168e3c863301348644309804647c2154c6a10cfa192c4b68a43161a10dc57640cd8e322d2204ec1eb0b39026e04d809d01990a1e6278c0b0d990a062d4870f13ba224a13ec54d000a153c58a4253a52624d20d9c1b31db1003606b8475001907062a3854b1815069e63f82868333015424986a524d500a604b81eb005206646dc8eb90ade069c0e089d913ae546c37191e319c1070604b81eb005206646dc8eb90ade069c0e094490fce0dc427a41c198d231c413e837707022604b1285b0834f276c56487eb0932) (q (ReplayFast.packedGroup 6 0x416c0b1855f006e001492440378002399c06e8e1902c6003482d855f034203b469880e71b0244ec77280151da63b54128892106221e54758890b13ad005600680011cce00546f0816301ba38640d0905b1a723f641c9839901ce34c476a818904a2157c18b83311d622fa45ec4015a5be28746a74001802a3b94000800d006d005600a8e4300ce3b9c02f92af1c31017e04680671dce005472194491bc2107c02f8d3101b20004006812d1e8e1ee429890bb00f20594a5580ab1da6365c6c080870622031413f8eb0811b019c77380151c8651246f0805f1a62036400084fb011a360404c80c71dd63b8c0948e1901fa14440cd4129802a390c03392af1dcd023602f8d310002005472180671dce13ec044808d1c32042c9468eeb1dc611ec1b6408d80be34c421f80671dce005472194491bc2036400084fb001a03f4046850303350236044841f0aae16f4238836c80bf3ba400080151c860034a768ee5006f04d44e84001802a390c0338ee7001a3ba4a248de1042e0614a768a191daa3bac7728d8108ee161c54b8c7d09262acc0008d410aba2adc1a786572c8a3b6200ac0671dce13ec0c7800d02d20a6400a817b12ba3ec450c924d1daa506c00382f7132623a40128e971da601f41fd841b084602d401b81f91dbe3bb421f83fc802b05a40338ee709f600340ab816d02ca096470c8101002a15542af961927c2140c20f8edf1dc60a440988ee5075a49ec3d28471101e519200ac16d04b23864080804500ce3b9c0b28157053213ec00687391dda04a400a8b6f0a0604c43d2808d1d2e08347c9923b1b0100560ab816d00ce3b9c39c8eed083e106c00a84151dca3b7c771800d13a228644eb8d811bee12aca4f805f0f1909660338ee706520d420b6c0671dce05b470c8b3d06a2378412c800523a105b6769829900ce3b9c27d804502da0fec20d84231dbe3bb401c966682db0a64769830f02ae019c773800d192a23a46f0825906c628646c0816d1e8d096676982991daa0b6412c415780ce3b9c0068d31055a057c59e8e1902ae3b4c13882e90aad09c60338ee707f6107c2118ee5195a3bb20abc0671dce0ab459e8e19020234c427d800d077a020c1fd841f084610540ab8ee51dda4f44a1d81fb03ea140c74b8eb104e21552156c31b1a620a640b480671dce13ec1e68e19055a0ef420f8ee51ffa24ea1dec0671dce00341748b6e855b3b4c6f08d3109f60a6401983cd1c320c6c76f8ffd28fe0ef4a1480450f321de418f82ac879b378418d80671dce063c006815906a20ca476983cd0aae00141d443cd853205a40338ee7083e108c20a8ee51dda3b8c49d8d910f090d460338ee702b200347e5855f083e4aaa194c1590e6e2d1218dcd311dd205a40338ee7001a106c18d8e1902b2155c28f81148637019c77384fb001a0ca42aa850306350ca60338ee708360a6427d800d05d232a45b788cf1da637841888eb11ffa51fc21f9603079622ec684431b811649f2174c10109f6140c0ab8130853305a40338ee7001a038406c80d31dca34c46c0841f22460a642b441578f3e055a14cc4f32581055e3db8ff880cf063c77580670a06142470c93a305323b5c10b8157148235c214cceeb0b0a00344e840679dd6161400689d1001a3bac2c28aa30a6e0a6470c806706363f2a033cee9031e00346f08ed7042e53b40338ee485333ba40c7800d09fa2cf46c08ed7042e53b47728585029e102c59d88350c2d0a4620f841b082a3202124c38f097905de0d5948282df061440941358b0e3baa094ceed001a103420484031dca3b7c77185c727520ebc14c40dd801a037477280ff81ea289207cc0f9195103760aa800d034202ec6f080dd07323b4c0a481411c86127401a800d00fa039c076854f1b0212ec6988351250227444e6843f088612ac2548edf13ae010c262869f1baa17241e640dd809a02ec06e81551bc2063c42a8ed31daa05047218135005a00946f482d902fe271a06eced50282390c0aa8135021a0d6c76c833f017637840bf89c881a309446918dad0fdd02ee08192de811f149428f82e880c3034c3fe8f26802310846b7400d9dd2004470c858100c23b9c2ca8593167a399c7728de101c2051c06880bb09fa360404785231dc60ffc00690e0817703440308ee70b2a399c0088e19167a37840a385931dca03847758581032a1edc3de880b104602ec2a385231dc611cca5494a7287e218c76f40d18a0602ee0308ee70b2a164c77280111c322cf46f0808f1b02509c76b85811cce03840a381950f7242ec2c98ee50b2a399c0088e19009a04a43b0856f2b2224ea047ce671dd6004470c8159011e48ac721408f828e05dc148406180223864026853703d601842818011247e3862030c0111c32013429b81eb02aa449412480111c32013429b81eb0b2e023c0308e431a62004470c81551dca3bac6f0814b01fe14dc66d80bb1b02039c04580dd006622cc06887ad02dd034620580111c3201342c08801106a1de42a281ed08223dec7718eed08e618141f040bb88ee0342047ce430492004470c804d0a6e07ac2cb8ee508163bac2c08a19000e36041458477011e207405d878d0f261e6441a88250ffe12cc2bf86710d1201846f0803502961de42a295b10e02184c194933c8493004470c804d0a6e07ac2cb8ee508163bac2c0850f1432) (ReplayFast.packedGroup 6 0x740de427b803a1b42138c01d18d9096600e8c66849300746324245803a2cb2120c01d18c508b600e84c6845300746284217803a313a0e7c01d188d069e00e8c4483370074620417b803a50920aec01d1879055e00e8c2e826b00747bd40dd803a0a92042c01d184901be00e8c0e80db0074606406b803a21b2034c01d17d5014600e8be480630074018404f803a0212025c01d11b1007e34385ff10324d8c35a401d803e23d400e81a6803f0a8c00ec01f003a03740348051009601bc02788e1051a05747e18d24809f055c035806d00d201bc48d804f20ca23ba027c157003e0074027804b0ade54a428d828f00d601b4034806f123623ec38581350d1219bc00f849d0d7205ec43885fd0eda12e48a288ee82bb01ac036806900de055c48d88fb0e1604d4337801d093a0144027804b051a0a0c7e1828f0bfa05ea0abc01f003a0374034806f28a21d8c98f84d8803f007c09ac0dd1219007e06e806900de137400f8135003a127445a806b009e012c036891b11d619bc344836910b608dc57088e0826b01440258aee803f0dc40cd88b5009a0074035801f234e049a026c2b30eed0076035806d00d201bc00f804d003a05d41c1891b01ba28ec486404d82ae0374028801d009601bc0268ad929ca10b41ca838f093656a49fd8d22809b055c028804d0b32165c296813482af05740ab88e711d622d41b280dd121a0ddc035806900da01bc33787af11c20e143eb891a82af01ac00f8375024a055a0aec06b003e0574ac1812682bb0dc40abc8b51102409422e93ec81bb073c06e821102ae05742cc8597026b04d447d415d839e01440259115042d037606e822900a2073c02591150bfa055c47d88f502ba513c5de4229839e055c028804b009a14b488a8599042f2ef447a41cf82ae066e03580690341055e0ab80510096066a0abc1cf02ae007c00e81df02e9073e0e78069049e4fb4035806f0ade403c265846b2af5073e9f688f5039e543401b8baf0b71073e0ab94ed034f01440258bbc81bb0374035806900da01bc48d415781ba01ac034806d00de246c45a815711c2413c453876d23c246a447381a72b0624bc48941a79202238c47340dda70e22d40d380510096445482c83770d3a23d447580dd078223841a589af11dd069e5d58319225a2e5c028804b11f600dc48389130a7a2f5c57788f4833753bc5d9417b8d1210e20b6c66d12dd0576028804d1ede2d5c7ae4157843e0a7c350910682a33af41888ef0826b014402687da825b0c4476741298d42069a088d04f1389037634e8b97009601b4153838522cd03261c08395271a348c6d68496818f1c444d4408f9f1205cc0b884370d3e19e43348229013e08b41f582eb04ee0772046c111217a05d2044c1a9188e1bd2043c369210a4c3203cc68b084e128424040678a823db202fc4370df21a7c5b5910a80a7118422c4041976e2eb201bc04113a2014c53c8369006e0914529403780ce0dd401b838500bd00de4e8805314f20da401b804080cf27440298a7906d201040338385006d019e53389d100a629e41b48041006e3f4c26d9099156a074c5178ab080bf0a6c10f89d100a629e41b48041006e13947418a1904a1014e1b8805314a60e048f1829b09ca4e7450c81cf2392359a029c04100a62c0455b4053870647fc7e540419566014c55b869d13a219f415886c92a2629e402082bf21de3f441bb8a5300be1fe41b4834280bf17dc84587d3156218847e5404180a62adc559871b15621a7433e82b10d9217dc4e88a7906d20aa40208a5280a72acc7e5867d00a62a8c02f8a37152e0ac48848ab105521b5c529405f94f227441b480530cfa0ac488482a914a60df410d8ab10d1e2a8c7e481d90ff21fec84588af02ba1ec2029c75311fa1c642748053134a30a4521838905620cc4215405393a2299c1b580530446299c33e89d105620dc44ce910912162ac41548a5303b2177c08e8dd880a727441b5867d14f20af415891090552294c43a87f70ff61f8c45086d5224206dc0388aae80870dbc1639030806f03245948ab680670b2c17f40158206023c09b400d8312363a000c0011cce0374006805f1da900360008e67001a019c6f080531b5e34c41b180150302548c7214015801a000473380671bc236bc698805301ce360404480151dce056c89d8ee5081600cc06e8e19028a2744128804300f20bcc769849f040206ac77680370f1642ec28294aa80f30004733800d00a6039c6c0815b22763b946d78d3101ba386466b83b31c85019e0008e67001a005477380dd1c32019c76a80791a6206244e88251010e0b6476996291fb20e4c07383171d6206ac1894087822e271c46685f10a7a276203cc0671daa00d40008e67001a472400a8ee701ba386402280ed1a72286476983a105b20c447588b7f00f2078c776874307020e140a88f41051605fc27a40798002399c0068d391da6037470c80671daa0c4475882d9074203b408b807904820bec13d89c7289605fc72140798002399c0068d391da6037470c801500ce3b541888eb10742171494990030bd20e041c2827b0e7e3d040bf8ee91c86283cb3d40678002399c06e805f87320e3c6cb40378112280405c8ee304ba308200ac0011cce037470c800d02c6005476981a120b603b469888e91bc200dc0c482491da900de0008e67001a))))) (q (q (q (ReplayFast.packedGroup 6 0xd403087b70f7a10fc8678d8d1016208cac881ed09663c4c1d6844307ba34ec3008f9308463cb20a7c00301a63c8a05dc0e101763c7a0a3c0df00ca509c0ed400380ca14dc18c80651ce6053c29b80df02963cac1d88fcb2746587479481471e361004283829d106620dc405882307c20f6c1d5941900063c7a0a3d0131fbe3dfc94193a113e9037e79580651ce6037c7918585028d000e0708003096612c4300843f244a3cb20aac0d908ba34ea06fc0df1e52147c9578114828f00dc06fc0651ce605546f9814701be168c2918f1b1e3e1604281817d00ca037c2d192af03b5069608e8a6282fb0ffc0a580651ce63cac10187c10f6e10fc40594a928ca3c4c1d5959082ab037c03285a30a4a06fa06fc06502f9034e2c98f28802b05640328e73029a051c77880151be502ee06f80d901a602ec76a8d3b1b1a12e40d2414b829601940aa817d85d23ca20aac065029611c47958f1f0b4611cc20e414b967a01947398f2b006e161c78f80ff809a01c205dc0df01b2034c76a8d3b1b1a51649f3844f08be09ba032c0bb01fe3c7c79580651e46160c01b80ff1e3e3cac0aa8d8d08ee01942cd819f029505560388df3143211e20a5c0651e4637cc0a5803501fe3c7c2058155000e363406b817d1a7609d4152839d2c3a2f8c13991db1c8d0a967868f231be6052c01a80010742098c1b08f2d054a587213ac0651e4637cc0a5803501fe3c7c2058f2b0b0648fc2818393072a3bc400081fd295e559cb0e963b087e337ca3b417d80e237cc0be827488f3420c13a4455801e420a07fc0ff04ea165c9a0923e83bb03d40ddd61d0376106422a8dcb09ae51bc0ee4065967a46fc03285950216331c038406582aa44ec79591d10a463c6c78f847307fe0504024851f0a4a140c0aa90cb167a00b40868df3006a11e41ca800101c6120478989b510220e4c778810302920192240c41b2ada24242af44799e563c6c78f84731e1a4d9c1ad848108f2124a240caa106f629d223cc0e718e910762738f1a82073bc40f981fd040207e41398ebd1daa3cb474f81031e250a7e76a823f1d3d09d60a08e4684e73bc40fc82751d3d091e0fc8ef083b72cf44b541a581ca08fc11a82471d3e12149f3841d04ba0a7c1398f2d0dba15ac75e8f131e360694a8187cb03b5117607080df01a63c7c76a8d8d28b21a0c2278235090a09bc9f344579ce63bc40a680350ef21eec0ac8dff1c5109d677881f303fa080475e8ed51e5a09d4016929c852318f44c1415d85960bf2081c45705223c8c079820b02b6040c082884902ba38a472393651e363c7c139850b1d6a363222bc2910776587221cc32d12ae0bf2036c20b00d910b620f85991a9910ae38b871f0ab5100e5dd855683630ebca718457290617ac0d884830cd10ff610981348407038410143f9883e4a5a14cc59518e90816102806c835b106c14894f9041e00bc0d6829920fe50b213ec71903520cc413e873e87bf19c4276914487b3135488b83c0800703842398002879b040466943c389e200c20deca3503790f062cb81ea877b0a7c10f965e876749349ed85a283930c740e4436d8a7a0db2149c29314fd0db62b9913886cb1654014435382e6069a1a8c4a314bd0d263b48a6e868700a42d242e98b2607aa00cc0190d360ba403d828680331a6c2688018856f0b1c5a442b5854e1b3c2d282b7056a01ba199cc7f06263ffa151c4e91ff615b42c984ce84e3085c6ab411182b20a8a059c11d0a01023e2ca809680e301c444a8f7d011e276c088808f13b601c444a8f7d066627241bd952113ae19f47a08271043e0a7c0598211139e442c45e433380e222547be808f13b60dc482789c506530e048f1829b09ca28640684271811e276c03888951efa044404789db00e222547be9053108e275c1bb82c2816700dc04789db0aee2b5c4e6407180e24c1c4eb407184e259fc04789db065200dc8d489d3139a15dc05989d900e218ac37b90e31ee6242ca8a85e506662752059c08f13b60ca401b85772352274c5fb88a90fd21d2c1588363011e276c7b9931710f6271c8fa89c501662752194d30713ae46a44e9867900be27348a289cb0637132c5bc9389125245745de4271a28a272a0a9c2310d99023e13889cf233a2754387808f13ae1a1c271914b138a076418d8153287217fc1ec89d92152273218dc2bb057e271c8dc89c884e3450c4e28271227a273438e808f13ae19bc9ad919d0ebe27245e989d50cbe086c38881d908f231aa138c71d0ec60e0c859408f8d3a023c83489ce811f0c6c01b84e30e26023c34e90a9269e3f4c13883c3139a27244e289d32c5a272c2138699057e086c8bc431b8a061a742c0808f269e54cc7e9827113920ddc11889d32b9e19cc1b18fc103aa49248f8408f8d3a544c859401d803a023a046c01d0119022600e8088863300741fc4317803a0d2204ec01d013909f600e827c85bb007416e4107803a041a0e0c01d038103c600e80f0804f00740134287803a0a1a014c01d0051059e00e816683d700740f54097803a025a189c01d1b7d0bde00e85ba85d700745b042e9803a2b6a159c01d07bd00ee00e803a855b007424a42a9803a360a153c01d19150a9600e8ca0813f007404f42a3803a2b3a14cc01d29110a4600e895e851b007463c4143803a050a145c01d185109fe00e8352837b) (ReplayFast.packedGroup 6 0x82c18b806f07f602a47168e491e720f3479a4077999a162c6348a310fb901b61ca806b8ec61d943758f5880cb0bc40eb8369052500ce59e8033237d018e46b88c680c31544317874280bb3c1480882db14dd014e1cd800a808b17c4476816b00dd00f66a5807080731c64002873e802b108c6b7400b8072000c0aa8e72800700e40018d8d01ae3c7c067800b002a3ca42cb81ba800700e4067800b002a000c0488f2928ea5872001c0391a76036c76a80031c520e747788395061e3c3201cc00b1e4600e401e81091e3d00f601e80390b02002c79180151e56161473981dd1e5100f60058f2300723cac2c18f1f01d61614739800313da38a400a8df301fa04fc01a804500ee1e94029877b2c3a106401e4053801614fc791403d83da09cc0b0804e8073002c00189ed00c201740388053007a20840058f23000638a400a8df301fa5874794891d147e07ac2cb8f2b1e3e018c01c8d8c80c7002c79180151be6000c714893115ee39bc78d403993be00e2030c07100a6002c79180031c5200546f980fd027e00d4022806080bb01c4029800b1e46000c71480151be603f409f8035008a0184005801504e65872029c00b1e4600542058407081e100478f8f131e5a3c6c02683131de2000c714831103623af201ec0031c5200546f987a300163c8c07e807680733cb40ff839d1da9002e0018e29002a37cc09f8cb10016160401e8e73017600e402981950f6e1ee43cf879710fe047c28184e305760c7c9b48ef10fbe51cc16f81fb1e59014e02e80531e350176005803d002a3cac0268f1f08da00e40318e73017616040018e291be603f409f84730a2238fc0988d8d0f4a5164411949880a7005401e846d00721054029823f01de066c1238e9e80a700e400081f103fe07dc75e8f2d02ee3a7a01cc00b007a39cc05d8581000638a400a8df3027e00d40228053009a3c7c01c87790f76253a029c00b007a39cc05d8581000638a400a8df3027e00d402290cf0072034c78f4039801600f473980bb0b02000c71480151be604fc1ff840d080a3c6c7968f13075e014c0ca87b70f3e21fc281803880a700f400a846d28661dda01ec07100163cac2cc8f1f0b2a058c2c080031c5200546f9813f006a01146638af501da2864b3d8d8d087e035c71f84771e3610545a6808503da0004ab380bd081a098479682091d79002e00580031c5200546f9803d0836105478d805310fe144479540539e263c7c0018e290f4a203ca2b8f2a807b002c78f80031c5200546f980fd027e00f40b18d4d0abe140c39181310f4e1e943f8805d1de2014c1888ebd040a00040fe832a80bb000c71480151be604fc01a804500d61ce40008f2d01c610342db405385a6000c71480151be604fc01a80451de24464036800101c607f43bd94a3081a3c4c0d68f2c807b002c78f8e73006e161c795400b9e52107c005803d1ce6058c07a80f9009d00f620f800b007a055472380031c523ca40078d3b011600546f9813f1ffa2b44055403d9c8e00546f98455198d002e016800b0a0639cc01e8d3b29da3ca201ec0031c5200540568df280170054005804d005b058c89d400b885a3ca4a768d3b1e56002c78d94dd1e2653b469d8e7301b2107c1fc8b6f005a00e4796402d9de200546f980031c520114204820108ad002e73980031c5200546f980fd0a22002c9e84015802a00b478f815b01f63ca2016c015007a019472380cf01ce36340168f23000638a40808f2b13da11dca298076805b005401e807d005900f60328015007a014c96f859501bd014e032803d0f86159a01ecf230816000c7148045007a05140298d3b0b821e7c0328e4702020172029c03d002a3ca479180031c5205140328e470202014c7898a191b1a09ac3d2805d93da01da01ecf291e4600540ad81ed00ba020469d80531e26040c21f803d1e5a2f8478d85cb1e55040e22c8014810307b400a815b020610fc2218f13010209cc09a82f3096e3cb2081c05d1e46102c0018e2900ca391c0808103021e12d44f68588821f042479141039e46040c084c5831e55040e02e8f230816000c71480651c8e040400a815b1e5627b41e680770c261e9496f8f2d1046040c25f943f1e3503ee2cb913a81bf042408a402d9e52056c2ca802c80cb547400a40618ed61e7c03b403d83fe07ec14f40159ce63cac00a85810b0e161478f8f23083e23a2016c403037d005601b801502be000c7148e731e5602ec01e8503024a51240df802d01f6391c29093d121a63c6c3d28f29133e203c2c994331e3e3c4c23994a8807b39cc05d80151e56057c0018e291ce60494a2481bf005a009407d8e47007a3c6c4618511133e4f4479493fb0f4a50cc78f880f28ae3c4a01ec415085649aa01cc0031c5251cc7f38150802b0c6401b400381be01947398f2b0006161c2c28f1f1e523c8c0ac83f88007037c0a580651ce6000c7918159028e00f47e28ca90aae3a7420d841f08463c6c7898f1f1e5a012401c9427026e0054723802b0e0601840ff81f51b1a3b547498ebc807b000c79180651ce602ec0a782e5082a056406f80651ce64e8ca13813709ce00f46f98e47005a0094086810f142210ac4fa880d12124bc404483052231053e0328e730176000c791814702b2037c0a58f1b0092053c78f83ff2746509c09b80151be6391c01681950f82)) (q (ReplayFast.packedGroup 6 0x88c03a86ed06be54741d4400d844601d4376835f023e051411180750dda0d7c8b0811f07524e34375964f20fe36b4691800d028e126c0508b66801b088c03a86ed06be047c1d4814104a22ec41829161271a000409581e90016050c7558d5f0dd641fc6d680bb0aca00342b8414ba02a06247f7400d8b2a0f446818bc9223a40547f782d90019051e111964f20fe36b41ec85648287088c03a86ed06be458408f83a9271a05041288bb1060a06dcb2782570bee083c94893f70c82524468183fb0926357c24f8001177a02ec09581e9273e317458f83e8825734cc75b812b103e361203ac1431ad201d20a2ccd70751050e6d6958304a207144d281259f66069c2b0953c80eb09445d88d230446593c08f89ab060a09a431b80751e0e0494095c00b1a6606246f2407584a22ec4111811f13560c1483f8075023e26ac5d882232c9e042412883051a4609a4038812b026f2b1c4f88b3f27ae2cdc6cc8ad28257047c4d582511762348c111964f060a09a4095834902630dac005412b823e26ac1288bb11a46088cb27830504d218dc0058d530312383203ac38100e9049651c93c5158d047e1288bb1044606bc1ac835f10c20e4c08acd0700e1043e8bb915d04ee01f430541099a460e0c081d05f2361040612481711f6615c4a9e856500621b9437581c516222bd403840f981ea4102079c48d14f903ae11890588083158c02040e384322b2206fc0e91aa9036e027832d12c103661768a9281a70e4c7fb40cf854e084419c8337019e085cb1340cf8672085c15a40c5ab220f2c20c859a817f07ac24c80368177038c06d8d46815b0dbc00540ab9f72169401b40a586620ac41ba83a900a62f74153912d04ba0e244b082c702b60d7c89d8c7e814301742b2409185620dbc0ea408587a600da040c6e7017d01de1bd8a2880d70dcc0a1405180a20d4a034d5a90501019664d82dc80c71a74325405d8b260f02029c3a100060e8a022c14d052d00ce1b580a4802f382416c8f028007000c00b815b073a0e547e38127003600ac02240038006005c0ad839b073a0e540928b3d109600ac0ae801b0ae239c44bf8fd6803735d4463401787360e741ca801b002e4e7401988c7008b0a6c7384033828202b200bc29b00360e741ca8ef50736002c00d801707360e741ca804500660b6452f4045802e006c1ca804500ba018c9498e711d4200ac0d191bf1c5a014c3cd87c725e5018e16c81491d86034c0f981411c9223943ce87f10656128c538405da1323f540699367247d014e1b48920808b006c1cd839d072a00ce129803301a5006e1cd80f3073a0e5400d829b008a002c0298141237e009408680c506b63adc7228d85067e09945254053872a0e741cd801b053601146878e1e808b39c47ea939d213202a200dc29b002e006c16c805280370c34187839b073a0e5400d8961273a2d7c7388a712466050470b401b87360e741ca804506f2330484c8a491faa006a022c39b073a0e5452f8253003700cc81b4017802e000c0798a24802f0e546fa8db1073a0282001c19d008a0a6c079839d072a000c8ff82ab00de0e7c90f80a9025603cc037874307fa0362001c003072a193c1ca839b0562000ca9e807723623eb49c9808c80070e542ca801b00ba018c001905900c9000e031805d003616541ca800325ba3624032400380c6017400d8595008a0a6c1cd839500ca514484c90791faa000c3968071159a0d0400b4065833a0114095829b07360e741ca8ccd015602ec537406380ba0674022812b05360e6c1ca806326ce08fc048807080c701740328465247e0a6c949839500d6017400d8595008a0a6c1cd839d072a018a032c29b00ba0e5415880650dc20202032c0450562082c91f805d003616540ce839b01e60e54a3c841100d24264032406980ee017600d85950b2e011414d839b01e60e549ce822f1ce2033c07c810101be1b9c16791bf0a5e50bc02e8fb51f4a01a41058d2080d30e6c1ca8597273a037c167805d00d203cc14d822f092e19841ae8fb5033a1334ab9405d873609241ca939d00a24e4c0d380f90202006c14d8e71019e165406f82cf237e14bca1786e7238e0cf40ce804502560e74147808505560ac417c83e528f203ac02e40f981f2040637680de81f3037c0ab839507364e74067939300a2069c1dc856f01e60e541cd859505364e74738801b0be608bc2cb91c7067a0674022812b073a0a3c04282b1078a0f4402e849301d706e44d883412051037e1ca921e819f1bcc067401b87360e5400d86f301be033e2b0835a8037084c18b80f3033a2f841fe804505360e6c1ca80cf0c3e037c9ce8fad243e078c0e886ed059e17d400d8973012600c206fc29b01e6033c1ca9099033a0ff42ca80450256333406ccdf51e6a13dc79740cf819e03cc109819d17c20a6c2cb839b072a0ac431b80d900ef0a6c03b40d9845e3eb411184930d5e158c6da40d3912e38b2067c0f3042606745f0859507360e549b391c720b248fc032c06500e102f65de8fa880c7000c0388d4500c602ee77a8f350e4a3cea056c35b059e46fa055cb81191902460018d45011734f40c48df480db35142524045853606741cd80f3073a0e540369289008a0ac44d582ff0dda02063b1807680db0ac4036839516620e741cd8033053606742c080f300ee1c8c022812502ba) (q (ReplayFast.packedGroup 6 0x268c59741018a2a09241c78fac819303eca9486b101ea13a40768f95172601c402e8b3d02ce320c2da85370bee032448b8b8a819301c43388e51019216ba07fc3df154103ee35880f509d203b47ca80710ada197c333805d167a03ec0808afd1ca216cc50c80fe820303eca9486b101ea13a40768f9500e215b421e865f0cce017459e964328e2000c5d480ff8942546c83283770512293a07dd52901da546c1bb837b1f5a29ca07ad5291f323fec0a092af0c464492076c141255e0c6206ac6d310050326383936c818b1f0c46e40bb8ac2269202ad14b227a1aa421b877f01e2043c02a8ae515dd02862ba8aaa813b0dd4005409180460c62045c5bf11fd01fe01d804f0122027463b404f85620244163803b18fe0d7c36781a928920bfca39894313ca112c1f3403b858e00ec17f80ff00060e4c1998ff6807700ec03f9289049100ee01d815b042e44ea01dc08b06320b1c82e80a1009e022c01d93fb03bd013e163838326ee150c8f2805311824e3c3758667065e013c2e8809e8143028411180bb01ea0b1c1af928901fd02ee163822306be02ec19684392a3a26aa05dc0a1058e088c1af91250116013c209852c81430cbc4b0815b27a9022e163808b1f3e0b1c04582ff02ca0c0c106828c8117057c045828d058e4bdc21c408ba5ee024203ec283192e271203ad53d07e501b64358070804b05840124067937e1c2c816805b114e18243b681850e95016e41388291efa226c417403380060002012c025006659ec63780ed099a019c02d817b0d06388c2cd4067804a00cc637967b00b608b2019c033000601d2019c06d004a335c1cc8393063a000c02d8067014200cc0a091ff018a11940f180c90152022c943873300fa17cc05d86da8117124c045852d03ae361c78486451e15032607d8af4818b0e6405ec003001901f67f790150312002a033c05b00da00941cc800300ce01f40cf80f504a2348c6d6800d092e1194ac5909b07e60fd40e885650e3e1a045858aff011a2ccc08589091a9e2fea05dc72d273a359a033c05b004a000c0278be10826335c1cc806702960034396406d804a0e6450c8033271900960368a1900da016c0bd83990726000c05d802529d60312012c003072600941418fad0192019a012c06d01da009402d817b0732000c5bf833b0c4e4e9205dc06d01da009425f805b062605ec1cc83931f5a000c05d830503561714126861f2086244405e800a81770e641c98fad000602ec0058283019335140d98acc81770e4c8ff80a180b60cea012c06d0142016c1cc8d39000600941cc83931f5a002c9d580ba818b54cc6b140bb8e5a3fbc0bf8cce804b03b407d822d016a00940938cc6814301b469c8399000602843679543042e083490040a180da34e4153872e80db016c19d839900660e4c00193ab00ce348c925953300d9016e02d83990016081c106807b07320e4c49c800328962864111821f0175016e19b820707320e4c00180a11f5a016ca04800b0177325c56640a1a5860cea03ac3991a46194c189954680cf0e64005405b87320e4c001820d040e0a42025d4b7013258347cb403380060e4c068402f818a58ca00bce3b025a3c1a007cac703724042006c00d0446004c007801701da512cb3d802f273a469c02990710792012a017c00d0446004c007801701da512c1c98743041e5474a658381252659ec50c824f014215946378be329da04f402d8036802f0d741af8393073d003e124800d01da088ca25800f00fe070c637800d2cf603b412781252269003e0b8800d01da088ca2580332cf6014ca8e896107024a4c50c801300ea00bc0e380a118de416c7e5813d079e002c02d800f2a1a005c03340a1833a08b42b7859a80eb0034049967b01da088ca25803300a6093ca8e896107024a4c50c801303a200c409283c72a7a44d4a768c6f1f9604f402dc0011a3201d402d8f691d9a369c20580d480eb3d3c7648da31eca101406a405b8b063b1c7a583b71b3d00ce0b08393041a469c19d4013801a03b411180131f662262009c249001a59ec0b18c6f01da0a64a9e80f9049a004c711804e8027070c028400d80ea004c006822320fe36b41288249272200cc2b28101024a15440e1831716b601c2019c24900ea004c00682232c9e41fc5d882512c0615840198595075224e439992a30e6e3482019c22304a236b483f81008027004c1118bb104a206bc1ac8393014202740424013801a00cc00983a8806709449ce91a72362359c10795d48027088c006839f06be05a405d80a104a21d0c10785f706ee0424b27907f17620cf403a9161033a0c5c064819f02820c1466b938d026a0bdc5f080131abe047c0198cdd00b603660918070806706e403880d90066109c2508133174e1d9c5d24033963a00cc5c740d983ae0364091c36b14c5047e54381d709c6047c02d80d98af2036208fcb1706d6278205dc0a1001a088cb278d23176209443a1839f041e0d7c03a80c902820c140e88e3d005e54b482d846e81430034050874304a22ec411180bb035e35da05dc0a1001a1d0c1288bb1044641fcb278109001a02ec0d7822306be45cc18c84d5024600ea05dc22320fe07ac2b840a19762094410784210446593c31d810920fe028418b94e481430c6426a8571164200ea03ac00d03aa560c006951d29850036006811f1356) (ReplayFast.packedGroup 6 0x660088009063203b4015800f071200440048017063203b4a8e819d0726495417f89790e5a002a008c00909d23fec2b681eb122a000c6d680171ff60174274856d0cbe196400481eb00061b341c78399002257940574011aa52005c00784e91f2a3fec2b684251726017432f8659001207ac00186cd0e820d8c00d8667071e0a240088915167a1292008ca03148a0ed44c780d51389003e0049051001e3fec7d68249071e009a007c0090632003c0b88009237e03ea007c17120a2002401392df01da067c0ce852d0022003c038401192c2036c1b783e3013e034a007c0092a524144013967b03be0024828802701da14b400b833d00ba000caf28025001e105ca94946f09d214bc5fd8ba313fe179a007c6cf001d0026a9484e90a920064004871f00f603b40b881730a6a31541668b4900ca1bf2004c01900f600cc29286e10032414419e80710a96151c2a480172a5213a4a248171009e403c7cc82410cb2197c6e180110b32000ca5b819f062e036c01284cf00124e640dc81371e010046a9485a10db200440dc8838809f00641b885630b2a0064828805d289200cc29086ed067a01c42a585470a92005ca949161011a290404c804f00ad026619e81b91246516494284932c721abc11c8302811b0ac481781b9124500ce00c85470a9213a44d2807b02e600cc5ce8b49011a0d54a9e80530b2a58e40cd83a480f70dc412440338a92006437e952901da05c40b9803305d601961b88220806713a407685350a92006437e86e7134a41442a383f51f7e54f402e859500ae0dc48b0803280af152c2a381c104f64a1c52040338d5e1fd200cc54709d203c400c871d1fba46745c983f5255e12b402b401981e2152c2a3854909d200cc03d81c1054603b429a801907ea019437c86fd013202345a4401980f6152c33e801880f7152400b87dc806754a42a480170dfe1c7c019807b05ea2b1c08c88a314fa06e434791990e821d7203dc54b0a8e070403d900f00ba165413d95c5075249dc083407b8cb2197c2679641050e03e410a85c28067148438f86ff2a52152c2a38549002e0d8c01980b506ee0e241c680c912b60a8c350827100f6453c06f805d201e199c7f8964081bf09ec104812881930bd45638119114629f40dc868f0eba2e1445340b58a4a152400b80af03820e9c2cc8595099e403a057cac7023206e454440338a421c7c2a585470a92005c1c5839700661d04666895b05461a841808d3704e100ce4c98399071601c480f83970a92005ca9487dd05464a141ba963880231344269900f0cbe199c32c953d1f3213a407d854b042e004401986ed0c4a532429a40118cbe199c0199641002213aa019c2a91aaa082c0f286ed036900ae5e885952c79006e07394b71dc1005e35880330192579400d80170cb6196432a8b211b6a18da00bc6b100661964807805d015e1654a9480c92bca005c00d80b52892152c2a3865520d2196c038802b1b6a1bf431b918713ca10ac2fa83ef011900ae04c802a816b024c05a86810d75006e00b80330cb202bca24900f0b2a195402e9529003621147d18fef047601c40c2800a8037005c0198659015e403c2a5854700ba032407f801b002e00cc32c80af2892403c2ca865520d2017406495e52a5201c48a8802a80373ed44dd80e901be066c00d40ff802e00cc32c80af2892403c2ca805d182e01c2057c0330cb2403c02e801701925794a9484e90a5e14b40f5946f2a3a02bc0018001178e3fbc27b8cca815f195432d86590d6236d42f34033802e0324af286b12a5213a4057967b01fe2e8c5fd852f0a5a03ec02e951d28de554c2f381012a3a301c08486b3006504267008f4b09ee3d92080c24b1ee2383427b8f5481ff005ca9480af2cf603242818595289216647cc94b71ece36947b984770dbd03eea9e8f9909d22e8c29694c90b3502be00b952906325124057805d0db203d6b078070815f005c18c854b0a8e0324af295290b0216842b180af28b2211404980b51af61ac427480fb0faa03d48ce842b2c7214d42f585e31fca006c505838881f751242818cc31fde40f47d1879f027e59ba07ac0f50faa462c2158dc881eb580c1598636815f02bc00b85a10ac60c64a2480c92bca54a42c0850301ea01c459086b101f609e42478b6b182e087c3ea917681f71ac44b1846729e6261a07ac47119e2124ca3780711c9e12bc214857b080a20ec41e87a31046251425840af802e16842b183192892151c06495e52a5213a4057871d26ce467429a83f501e20d3c08a40af80e25124358802b03de453c8ae8c170d761f543538db68057341c2578e4f1a0a1224015836f00e6128423b8a61023a3572039ca6313e6097a015cd350942312a00bc0c92bca1ac4a9484e91f2a3fec2b68b9300ba196432f801703d6151c6e18071005616d492681bf035201cc38f954d1a1628640de8bbd189500ae03885370d6217dc0158c691ca225ac2448363135900ae92681bf03521c7c12d401789d215b421e86590d623fec7ca80c92bca54a42ca8ba317f614b460095531ba2020ca38805d00e2000c0578ccf202a0ecc96f818100560d0400581e705de005a064c6b101ea13a40768f95172603eca948071019215b421e9471167a017400180af020217dc07f4101a37e043401580032a5213a4076856d087a51c45c98101019a)))) (q (q (ReplayFast.packedGroup 6 0x89c115808880a303b4008404f8942109c44e8895102e206c4278f7d29a6111c03c847d11961d6c83e826301724b9c0c94027804e00dc028808f15421dbc54a8689260e227c3d988951efa226c3f18829113a213c33788f311e2013c829904f14c657bc038816906d60694150818b03220c842c3858514121ae405984090cb9023e02893071136023c1c187652132198454d91a113e6579c9b38a9480a32a7404793871542014444a8f7d02110146047874b00a20362047ca75137a023c5508fd3225a1c545278a9d164e4c1c1b3889d14c6422c61685f70fa6467454d408f94ea01b607287d680a346a42258a98809f01c4028804f136d01463a9800f014a2c0454e4027820e226c44a87e31efa042c54e810d067a043c5509521209e0ddc52789b714c6009c0368a9e804f27cc0138549011e154c2a88a9501ba579c62d953d15364b94028410f8706036a086c10b153a041c44a8fbd1efa29d44de885d1542036c2208fd323e20ddc527922114c5042e08388951efa226c0858a75137a0afc10882a7152a025c271871316a1042e9c38aa10213413c52783810585041e8a28a85260e2a742358b79153e26f452793871542413c45487e300e221ac8d48a63262e2a62055c1070ae2000c055410780060c62081c319001247fc1bb8fd3233a1c5485491f10a660e3c1c9807102721d0c6a592bd03ae299452887af14ed040683e88a70eda478403840ff90ba22a403bc5a700ed03ee601914481f3086c1be8697210d03b611880da81d300cc56340df91be037c07982f1137a45ec01940e586d201c206fc06b158d036e9b391ff0c9e00a4001801081ab0e949c68c9681a714f4019922c812b1a8433e821f12da02541de40d1944617b44f48a4a819315dc56e40c58aee480a060c08700e102f606087c30b2a02f2060d449018902f60ad92890acd02d61988052815f1a740a940a1934a15847d640898786022204fca5114ba1dbc52c409989ca0394068409182b636bc90d964e802b058c00a4031870a149a008c091002200c456340118022002475c82f08023140c048919d22963ae403580f300463d8418c8011137902469c380910d3a0d2c99b919d01e60bc41608b39228a17dc44e86cf2116452c260852713c626f2048c69d06964cdc5558a91228a226c8ce938715862a0415f95e680ff0dbc03f408d88962afa03dcf351e72161473a407789c6265a039cf7d238a1df2035c11914fd007e08280930dd601ac2ef400f801e00cc2c580710cde1d1c44d88410fc620a444e908b10d629c40d482c723c62974b448ac513ca2ab4ac981c92ac5005e1b58070801f005c019866f0e8e22547be894906ee226c420889d109e1a247d6817302e2007c039800f006e2fdc03b8b4b23c62a6c5318ba103c101ce3378747112a3df44a4807300ee40b44524077a09e293a039c66f0e8e22547be968100e2226c8f180770af2298c1b5807280ef121c038401f806619bc3a388951efa25241bb8fad00e2226c42087e3105231a400f905500ee478c4cc884109c6558c183830f186101de1bf8a51126e564cab181c91491007e21b80330cde1d1c44a8f7d2d022274427800f164200dc00f80770bfe4d842c1864280ef413c52b401f80e200cc3378747113a213c8458c6923c61ab400f8a6b00cb0dac02ec3710015005e019866f0e8e22547be96811292226c42088311052005c625805d1642198a02ec43700e231a401989850aea00dc66689372b2614ec27195630d5a0d4408b830f0a320f547e184911432030402e90fd297a1e4200bd681205a15dc4c28017006d00ce0198065159631a49014065806601c43378031156a01947e886ab070a0a6c4b2821f0e363a0c50c8ac304a22f7c597868706c62a446db84ab0682383a032ca5b010e2a048dc838306e246c45379099203a0dac56184491d7500ce0198acb00e20194537836b12ee2274845807715020e0c84c8ac306e246c47d690630206407452d84490d52031c54f915d08f635ca03bca6f12ee2274845889b057619bc0188ab5010e296c7e886ab0dfe1c6c38e8ac315561a1ca9585730a1a2a7c2ed84371b6e0d02032c37500e200cc565800b06d240aa019c07100622ad40508ae71f122c840b48ac3006629bc032800b06d22a048f1844b14b60d046cc406586c60dbc03b8a80806701c41b58c8f00160dc45404031806629bc03280311596478c3ba4065950200cc537805780e2013e1b4809c806700c45658033191e2a02019c07112ee227c3d9889b10520b4c1b580332a523454548811d1c12017470084891f1205a40c5818d031e110c91e81ea806725dc44f87b300622b2c1b5866f0d122aac226930506ee138c08e8fad1be205a429b818b031e0c62018d19d158616a43378747113a226c8458019001200c45558a9f09c6265c354945108d21dfc21b8a81070e01749c684968063467456185a900122aac27189e3132e296c8398a808023004402a402b886a00c2013c371017a0c6200cc017012100467ee86eb28a21aa47ca822908d24e3402e8fb4801300242748011001e03b400c852d2bca03c400b831901f6000c0cf819d071e0e6402e80af0d9e105c6b78bfd18fe3be49c68c9c8033004407680090a5a00649b38011001e005ca94831900a603ecb3d951d0006067c0ce8071097e01743678741194d) (q (ReplayFast.packedGroup 6 0x4c4c53680711642490c554402da3fe0e0c8548715011213a45e8919d0a6a03c46b04025a29629640128ac723fe0e0c53f80e5164d009600685810e4628fc03583830eca19848d08a6d0fb22684038888706d61f841504007800e0ea2006c071006e003453f8369004a0024554402595f2573c564837701b5003601b8025001a000e1b794c3011e000c0ea951d2b0500360878ac914da0dac08e801f14b20dfc11183710bbe37b46f3809700060032012c037021e2b1c01295f314d900965c48ac8803f0dc4194400780a6000e038838d0016000c003896b133e009400f82350bbe352a012c38d0006001c11f899e803f0e34158823116ee0092003c003071a001c18c94491a0e1ddc2b78844800f0ac41c683910006007c0268d070eee0fb400392af07a63f2c82a92af0e8611fc2f18882803f0ac4118838d06ee000c016803506ae002c1478047044a03bc00f824f0ac9011e59e9449010a1274a7680bf0c1a061c7098e8f0a12038c556866f1a8500d659e802d020a0ac41c6800b0462000c4588787289202fc30681870536384c747850901c62ab453b811b14a100b60018391071a00b401a800b0f0e51241588b3d1c7a14b405f80e929c2061c8ad4035a8920212016c391047e024c0828175043a4f1a003c003072233fc11880050562002c683804d12d61ddc13680ef250a118411f82fb005a38044dd925f1bf2375c6e68d13000e101416b81f9006e161c7598a71163629b2016c1851d0a0b647098e5d1cf629c42028037143207e407e8035000e35b406b89bf2c090096012802d00160da41a6848b0e1a19bc14d89c5235a592a016c025051e00b417a8b690cde4c1c14d889d1496213c34686b70bee181caf1402d804a002c03881a9051e011c56382ab05360abc3da84630d2e413c83288ab1152229c05090090eda1a0c3a391a9005a191c5b182350162099c2e787a92a9628f49cb81d307fa2d4c0e782ad036a048412c4047a60e22547be829b0083413c525402d804a000c1128d07133e002c59e95852892183417e81eb24aa356c7e58369052a28fc3b78b54804b1bec4b8815d07222cc200ac047009224644f78904800b0e3400280eb0ec6343484c945123fe4d9c06f40058562001400a8037000604ec82a91d102720f4c7ca861c802b00dc0028397071a000c00a8a89196a038c2c38437051e0d8c11b86850465005673a82e71c25001614d84e90006001401b95ef020a00542dc824127220dbc2324015800a000c00a80372bde041427494490a5a2e8c1e9802d01ee0ac465b84df08b60102002c015048600140258571087e0092025c003048603d2016cd010a5900961cb800319fe0e341b8829b199a407c69e87831ce900560028fcb06e20e34001829b05563334171811100f500162748397071a000c6558719000a00e429587430dee105c109863b1642178c4a880ab086208ca009c19f005a01bc0f68595002600242cc8003004a058c0008f0300963dd400a8b7b0e6a3b2c5c883111c6d012e01285951e0602f47048149006a16647b38f730aa216047dd8f5b00ea52d4034804b033100b600480bd0b2a16642c08003004a058c2ad80590846106c7ba80011ee63d9c7818e091eb634640fe81491f75004e0018012804b00942ca8003073201c405e8013198e2bd4458967b022644d2012c02d004a21dc02e8070804b009419880830732058c90d805f07260c7403e80990102426489e91cb0196325a040c63f0101026613f91e523960352040c16324361b3c29b8879158e2b2434b87be80fb1b3c9b3807d10f2296203ec1a908a247947fb82c70a3a4e34a778bbd004d0096012808302c6486c1c98c7501ce58e439b873300fa0204066402b818600aa041c0a70732058c90d83930132029c0b180b901060cdc2af40b9925a33ea053c16303420cc4a1e40a186d229ca02fc42302c61ce42af405d86620092022c01b005f160435882b1054e000404b8e8d019e0114781401b8172555c013800900be19dc02e9145113a226c44a889f1efa1ecc06c8107005e2ab434a801b0eae0ddc0148a7706ce03e41618a5080530b4c7d6807102d24f1c08e836b031638240c78028805f41ac68682f08037009c40b810701ba14dc532843f0d2a2e6c3ab8319005e1bac00d80a729a6127423b9339177a17946cd402f83520b1455385a9005e21f427089a505e100be1bb81a905720dec37a8a7709e213bc05092df005d041e37f870120d62ab206eca651082565c39340d9a28a226c42088290cf21c1429d84e312fa57d437081a901b20b548358a7081b3339c1b28ce2817302e4aab80270012017c552897d00a22afa05cc05f2aae009c004805d228a2e544d9889d0bee17ec40b8aa70cea1a6c24e867d0d8d017e02e80b90cf6017c26595fd24f6036401340b981722a4c8358d0d058102e638080b900be256c335867b0cf20f543a38a8b113a226c2d3908b106221042228a8d07e22a1c29d956309c61464185887c8173037405c800b06e234ba05cc2b100e20da41b58a730172298206ec31b004d0366a94885f20262ef202ec0d901ba2b2c02e87d71501017602e80dd81ca2a0403882b106d602e453740d9a0d6343454080e520d6343454080db06ee1a7483495cf155502e61ba800d00fd004e1b88012811f0cc41b7805281132e4c8ce847e80f3) (ReplayFast.packedGroup 6 0x2974002865500d61ab43538b870cde003c0138ac50146129c78a816d1f6e17dcae98abe800b00541b88a8306c60004538803700e22c9c52e821f23c2227c3b8889d102e001415d8b07152619dc00e828906ee0e2c8c487f3012a1934328800f095603ec22385f702f22db43a1401d802a2a4c1b88a8306c60004538803700e22c9c52e821f23c22274427881b102e226c0028a19017a09542558681157e05b4562801d00ee2ab200ec1830089005e00a800100ca29c2000c001002e029c00a80571506478c1b7803b14ba02945658c69003a226c4208021063a1ca42fb804a8043005400080571506005c4b0836f0076029c03f80a1012100768d4808c8003467400b806920d2005c75c8037003a009c8a58021000219dc8a2842706da227453b8aa719762942000c027229601a43b283770042029c0008eb9004a29dc47b88f9154e2a1c52882bf00ba02140ec809b0bee4af4b458d79211a3b1405b8325064e0f5c88e402580d2029c29e8025151a29341df89e31516422c02c888d166a0132012c5730a7a01a4053805d010a02bc2fb849d00a60d1c041888f0ee2163c0c7803e804302fc75c8a8115562b0c52d89e310ae3e440728fc8803b3ae402a4017804a005c019802b0e0e007401b8031019e4c1c75c80331136210439385ff0682288c010403180662a9ca56914b14a100ae012801d1d72005c01980370cde42641c2802b004e01c4983889f0ee22d9453b808714a100ae2d5801c804b007400b80370bba3ae40198025004e452c5ac8020804b3ae4019944d179a0084a568030804319bc52b80c114f900760078017806e005400b8309155a1c4c00e8a83057e4c1c29c84e3006a226c59591e709f22afc0108ac4803b005400b8309155a00dca618117260e463c3044017805a005c38c81a9002a0adc54140178352033416582c90e3213a4145802d002a4c1c44a8fbd1f0e05a400b886914b9005e01b801514462afc00b8ac5164225fc01386191525005e983889d109e21440b6930b093a129c1dd80270056195a00ac06d004a00f401b801723c61d4c00a801d1602027a00ec015002e478c1b18037003a02940558a51031e26fa00ec015002e0d8c3a988df003a019c1248afb0ac602e200ec5550e42092405d8f6c802b00dc00b91e3058e1c340d48753019a2794007801d004e15dc34a8335114e1db48d487470c8e112c01b870d032e210441f8753002a003c0458abd14aa2ae4799911f0b1a0dfc0ec8603008e114a00ecf99003a02042b8403d804a005c01b803d0aea15dc53b802716423e6453e8041112a3df48278a4b0d5a2c1c2b8403d8e1a0b4c901803d14ee012453e8b21004e1a543aa88a70eda46a453d806f0bd9012683e88a70eda01068d480d114f500f638681971062016c4218559137e3e9c304812f01c205ba012c70d006e00f43a5889b112a20c47be804120fa1d643aa8a7d0d2a009c5908a770ab2138c18a8024808300f402080a7006e1d2c44a8f7d1136210438680170aea15dc53b802716423e6453e904706ee030c540911f0bee023a020c0370e9622547be904f14962274845870d002e1d4c3f2800f1652031453b871906ee009c5908f8914fa02241f58079012500f60568017807a323c01b80170e9622547be807b0bae01240208a73009e017c0658a810192009c21b8b2100fa29dc52586971159013e33b889d109e1f949948a770bee4c442bb804e8083012400b874b112a3df403d897f0081005e00b803c81271ab4384868f07aa17840e98285000a002a044c4e92d1e4d6203dc07b007a040401b8577004e15d403d8049007a01c48f088951efa411c0448a771f3200dc0248577004e1d4c2b88ae301510226647803c80f7012401e8c8f14f901960988070809300f40328070807b00dc01e8a4901ae413c453876d00e246a453488ab21161d4c62b80d520ca0224049807b14c2071c0588027086228d4024806714ca29ac27480c707aa10bc0d340d58ede1d9c9838a6514d622545908f7d2676009a01ec0d5003e00f206ac0d501af01b452f40d5803e2924922904e811f023c2b840d3958a579c55640459642009a014c6b1005100b6358802c801b0114006402f805e003200dc01b0019033e35880d2812b025400640cba6f60032057c0af001901fe03f800c81230244006409f8d62027a01dc03b0019030e13e800c817f44b400640a5814a0032031c063001902f61de800c81730fdc006401d803a003201fc03f001902ae2ec800c814f0ac400640a198fe003204cd0590019024e0ef800c811f0b440064089933a0032042c9250019020e122800c810357b4006407d9486003203dca37001901d699b800c80e741ac006406f8c360032035c6a1001901a634e800c80cf1a6c006405f8cfa003202ec67b0019016633c800c80a71324006404d8d920032025c6cf001900a675c8a5d001a2944337804b0e1615d42bc8037004e10dc3a388951efa40841bb80290aca1b943758a5109c6339c1a2877d062a38da014cfad001a19bc3a3889f0f66025c014951d29862922025c00d1d72003a024c57700cd011e0a68b08806b209c414877d1136477a012c19700e621f444a91de801b0034012806d1591003653f800d114e1db48d48abb089601c48f08a6c801b0094564800d0e1a06e402d8a7f20fa269c3aa8ac123c6))) (q (ReplayFast.packedGroup 4 0x146a58749113a422c44d80030fc620a427f82bb246e005c18e88bb0865005e000802f0d12072c37b8581246e007418e81b700c2240c8dd83170bee0eec04b8e8d12a6383c21d80b2800f000401780051a961d2444d87e30016000c37b8a7115060af4170831d117600e406940058002000c002802f06e2007c005807106d625ea002c33106de010c0308007039a0c5a001c00100120004017866f000a2afc55687470b4e138c44d889526d2265c5388003150500160028001005e19bc3a388951efa1c34827906f003e00a2002c071000200bc00b80210e92001444d8c8f14f608f453b402180e2027400bc001005e0d8c6a58a3b0169001652f8a6901fe2992000c0051d72000401b801700e2352c0108033260e226c011802521320ddc30a4025a60e226c42080331d7254942ff80f280474c1c44e908b1d72297c5938a49070a136c84c81d32b7e29aa010ceb900c6026403a8073229617dc1bb86ff0e96226c44a88411f7a0084394834706462992010ca6f1502488452d4017806e001405f866f23fe3ae4000802d2152008c01380711a961d44005889d0716213c5a38742800b001400b401d86d61b5200acd4b00150016000801514e20aec1b1807123c2226c3f1910100020054538803700e2478444e884f102e0dc45418363164e) (q (ReplayFast.packedGroup 2 0x36c1c28eb9000e004c0ce838f00e2002c8ce810306d200cc53e84751495001e00280010032000a002c00d0001000e0008003001e006a001c001005e19bc0018005000e47cc19888bb002e2a0c5568ac50e8e138c2d489971135005e00380050041001e03880051a96001c00b87d714bd005e0038001005e) (ReplayFast.packedGroup 1 0x380010006036c0058009000a3ae41a1838f00e200341848014801b0004028800280170014000800301da11040084007893a001433780030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35092 : (runProg 6 (evenMask 217) (s35092,get4 s35092 0) p35092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h46 h62 h64 h78 h79 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z4820 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,(R (R Z7162 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z172 68),Z3840,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1174,(R (R Z4976 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2001,Z6430,Z2001,Z2001⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7473 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4100 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5295,Z1338,Z1338⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6739,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u57 Z3000 57),(R (R Z7727 u46 46) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z660,Z4596,Z660,Z660⟩,⟨(R u96 Z1581 96),Z5697,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2454,(R (R Z6981 u64 64) u128 128),Z2454,Z2454⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4869 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1863 68),Z6186,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z7250,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),(R (R Z5011 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2033,Z6514,Z2033,Z2033⟩,⟨(R u117 Z2836 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z469,Z4197,Z469,Z469⟩,⟨(R u27 Z1397 27),Z5383,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2223,Z6787,Z2223,Z2223⟩,⟨(R Z3050 u91 91),(R Z7760 u111 111),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4677,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5798,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7028 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3757,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),(R Z4897 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1931,Z6286,Z1931,Z1931⟩,⟨Z2718,(R (R Z7306 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z317,(R Z3993 u78 78),Z317,Z317⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5047 u15 15) u79 79),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2064,Z6622,Z2064,Z2064⟩,⟨Z2897,(R Z7601 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z551 4),Z4277,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1458,Z5525,Z1458,Z1458⟩,⟨(R u42 Z2254 42),(R (R Z6862 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3102,Z7801,Z3102,Z3102⟩⟩,⟨⟨Z888,Z4719,Z888,Z888⟩,⟨(R u42 Z1729 42),Z5856,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2598,Z7073,Z2598,Z2598⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3795,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R (R Z4940 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨(R u117 Z2745 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4056 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1311 u58 58),Z5232,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7671,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4402,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1499 u125 125),Z5572,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2328 109),Z6910,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7834 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z956,(R Z4773 u78 78),Z956,Z956⟩,⟨Z1790,Z6002,Z1790,Z1790⟩,⟨Z2639,(R (R Z7117 u64 64) u128 128),Z2639,Z2639⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z4838 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6130,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3860,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R (R Z4995 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2010,Z6454,Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R (R Z7483 u46 46) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4105 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1343 27),Z5303,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2196,(R Z6744 u46 46),Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z7734,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z669,Z4606,Z669,Z669⟩,⟨(R (R Z1605 u79 79) u91 91),Z5704,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2472,Z6995,Z2472,Z2472⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z4873 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1877 53),Z6210,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2701,(R (R Z7256 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R Z249 u22 22),Z3883,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1218,(R (R Z5025 u15 15) u79 79),Z1218,Z1218⟩,⟨Z2041,Z6542,Z2041,Z2041⟩,⟨(R u117 Z2846 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4230,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1409,Z5398,Z1409,Z1409⟩,⟨Z2235,(R Z6802 u46 46),Z2235,Z2235⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4689,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5810,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z4921 u15 15) u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1949 u46 46),Z6302,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2726 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,(R Z4004 u78 78),Z330,Z330⟩,⟨(R u121 Z1270 121),(R (R Z5053 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,(R Z6638 u46 46),Z2068,Z2068⟩,⟨(R Z2907 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4291,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u61 61),Z5533,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2274,(R (R Z6877 u64 64) u128 128),Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7806,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1750,Z5865,Z1750,Z1750⟩,⟨Z2605,(R Z7078 u46 46),Z2605,Z2605⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,(R (R Z4946 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1973,Z6370,Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u125 125),Z7439,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4066 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,Z5254,Z1317,Z1317⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2936 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4418,Z599,Z599⟩,⟨(R u62 Z1510 62),Z5585,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6934,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3317,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z968 u91 91),(R Z4779 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1799,(R Z6018 u111 111),Z1799,Z1799⟩,⟨Z2648,Z7131,Z2648,Z2648⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),(R Z4844 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z6153 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,Z7197,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1189,(R (R Z4999 u15 15) u79 79),Z1189,Z1189⟩,⟨(R Z2024 u111 111),(R Z6478 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4111 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1349 27),Z5333,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2207,Z6764,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7745 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z773,Z4619,Z773,Z773⟩,⟨(R u96 Z1637 96),Z5720,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7007,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1103 86),(R Z4885 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6229 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2707,(R (R Z7277 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u86 Z264 86),Z3970,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5037 u15 15) u79 79),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2052,(R (R Z6565 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2859,(R (R Z7577 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z515 u15 15),Z4250,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1433 96),Z5404,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2239,(R (R Z6828 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3086,(R (R Z7786 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z849 65),Z4694,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3451⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z4928 u15 15) u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1957,Z6318,Z1957,Z1957⟩,⟨(R u53 Z2735 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4028 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z5202,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2073,Z6654,Z2073,Z2073⟩,⟨(R Z2911 u128 128),Z7641,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4303,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,Z5552,Z1479,Z1479⟩,⟨Z2285,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2285,Z2285⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z914,(R (R (R Z4744 u15 15) u78 78) u79 79),Z914,Z914⟩,⟨(R Z1763 u106 106),Z5962,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2609,Z7087,Z2609,Z2609⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,(R (R Z4951 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u53 Z2756 53),(R Z7450 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4077 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6716,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2943 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4498,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5660,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R Z6958 u64 64) u128 128),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3337,(R (R Z7848 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z976 4),(R Z4788 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z6054,Z1808,Z1808⟩,⟨Z2661,Z7135,Z2661,Z2661⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4853 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2691,(R (R Z7237 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1209 86),(R (R Z5006 u15 15) u79 79),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2028 u111 111),Z6494,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2822 53),Z7513,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u42 Z447 42),(R (R Z4119 u15 15) u79 79),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u27 Z1363 27),Z5356,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2213,(R (R Z6778 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u121 Z3028 121),(R Z7751 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4652,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1644 96),Z5747,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2498,(R Z7013 u111 111),Z2498,Z2498⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3750,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4891 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1913 117),Z6254,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2714,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R Z302 u15 15),(R Z3984 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1235,(R (R Z5042 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2058,Z6594,Z2058,Z2058⟩,⟨(R Z2883 u64 64),Z7590,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4265,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),Z5409,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u42 Z2243 42),(R Z6845 u111 111),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3098,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z873,Z4706,Z873,Z873⟩,⟨Z1706,Z5846,Z1706,Z1706⟩,⟨Z2576,(R Z7064 u46 46),Z2576,Z2576⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3787,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1127 86),(R (R Z4933 u15 15) u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1963,(R Z6338 u111 111),Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4046 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,Z5226,Z1300,Z1300⟩,⟨Z2079,(R (R Z6670 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u57 Z2926 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4373,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1495 u125 125),Z5566,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2291 u106 106),(R Z6898 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7824 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z935 27),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨Z2623,Z7097,Z2623,Z2623⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,(R (R Z4972 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨(R u117 Z2780 117),Z7466,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z384,(R (R Z4087 u15 15) u79 79),Z384,Z384⟩,⟨Z1334,Z5281,Z1334,Z1334⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6732,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2976 121),Z7713,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z654,Z4550,Z654,Z654⟩,⟨(R u27 Z1564 27),Z5687,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2418,(R (R Z6970 u64 64) u128 128),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u4 Z984 4),(R Z4794 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R (R Z6098 u64 64) u128 128),Z1816,Z1816⟩,⟨Z2667,(R (R Z7151 u64 64) u128 128),Z2667,Z2667⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R Z4822 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2674,(R (R Z7166 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,(R (R Z4978 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2004,Z6442,Z2004,Z2004⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7476 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4101 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5297,Z1339,Z1339⟩,⟨Z2189,Z6740,Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z663,Z4599,Z663,Z663⟩,⟨(R u96 Z1583 96),Z5699,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2459,Z6990,Z2459,Z2459⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4870 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1864 68),Z6190,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z7251,Z2698,Z2698⟩⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨Z1215,(R (R Z5022 u15 15) u79 79),Z1215,Z1215⟩,⟨Z2034,Z6526,Z2034,Z2034⟩,⟨(R u117 Z2843 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4198,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1398 27),Z5387,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2224,(R Z6789 u46 46),Z2224,Z2224⟩,⟨Z3052,(R (R Z7762 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z811,Z4678,Z811,Z811⟩,⟨(R (R u96 Z1655 96) u128 128),Z5801,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4898 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1937,(R (R Z6290 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2721 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z323,(R Z3994 u78 78),Z323,Z323⟩,⟨(R u57 Z1253 57),(R (R Z5048 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2065,(R (R Z6626 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2901,(R (R Z7604 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z554 4),Z4285,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u61 61),Z5526,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u42 Z2258 42),(R Z6865 u46 46),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3103 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u86 Z891 86),Z4726,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1735,Z5859,Z1735,Z1735⟩,⟨Z2600,Z7075,Z2600,Z2600⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,(R (R Z4941 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1970,Z6354,Z1970,Z1970⟩,⟨(R u117 Z2747 117),Z7428,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4057 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1313 u58 58),Z5234,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6685 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2932 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4405,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z5573,Z1500,Z1500⟩,⟨(R u109 Z2330 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7835,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4775 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1793,Z6006,Z1793,Z1793⟩,⟨Z2645,Z7119,Z2645,Z2645⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z4840 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z6142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,(R (R Z4996 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2013,Z6462,Z2013,Z2013⟩,⟨(R u53 Z2809 53),(R Z7484 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4106 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1344 27),Z5306,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2198,(R Z6745 u111 111),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R Z7738 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4608,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1633 96),Z5706,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6999,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z4875 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1881 53),Z6214,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2703,Z7259,Z2703,Z2703⟩⟩,⟨⟨Z250,Z3884,Z250,Z250⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5026 u15 15) u79 79),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2044,Z6546,Z2044,Z2044⟩,⟨(R u117 Z2847 117),Z7567,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4234,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),Z5399,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2236 u111 111),(R Z6814 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R (R Z7767 u64 64) u111 111) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4690,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5811,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7038,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1120 86),(R (R Z4923 u15 15) u79 79),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z1950 u46 46),Z6306,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2728 53),Z7381,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4008 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5055 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,(R Z6642 u111 111),Z2070,Z2070⟩,⟨Z2908,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),Z4294,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1473 u61 61),Z5535,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2275,(R (R Z6878 u46 46) u111 111),Z2275,Z2275⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7807 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1760 u106 106),Z5867,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2606,(R Z7079 u111 111),Z2606,Z2606⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1156,(R (R Z4947 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1974,Z6374,Z1974,Z1974⟩,⟨Z2753,(R (R Z7443 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4068 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1319,Z5257,Z1319,Z1319⟩,⟨(R u121 Z2123 121),(R Z6702 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z607,Z4420,Z607,Z607⟩,⟨(R u62 Z1519 62),Z5657,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6940,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3323,(R (R Z7842 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z969 u91 91),(R Z4780 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1802,Z6022,Z1802,Z1802⟩,⟨Z2649,Z7132,Z2649,Z2649⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z4845 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z6154 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2684,(R (R Z7201 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5001 u15 15) u79 79),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2025 u111 111),Z6486,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2819 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4112 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1352 27),Z5336,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2208,Z6769,Z2208,Z2208⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7747 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4620,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1638 96),Z5733,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2491,(R (R Z7008 u64 64) u128 128),Z2491,Z2491⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1104 86),(R Z4888 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1907 117),(R (R Z6230 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2709,(R (R Z7282 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u86 Z270 86),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1224 86),(R (R Z5038 u15 15) u79 79),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2055,(R (R Z6566 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2878,Z7582,Z2878,Z2878⟩⟩,⟨⟨Z523,Z4252,Z523,Z523⟩,⟨Z1435,Z5405,Z1435,Z1435⟩,⟨(R Z2240 u111 111),(R (R Z6838 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3088,(R Z7787 u46 46),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z851 65),Z4697,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7053,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3782,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1124 86),(R (R Z4930 u15 15) u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1959,Z6322,Z1959,Z1959⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7391 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4032 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5204,Z1288,Z1288⟩,⟨Z2076,(R Z6662 u111 111),Z2076,Z2076⟩,⟨(R u57 Z2920 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4309,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,Z5555,Z1481,Z1481⟩,⟨Z2287,(R (R Z6883 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3211,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z917,(R (R (R Z4745 u15 15) u78 78) u79 79),Z917,Z917⟩,⟨(R Z1764 u106 106),Z5966,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,Z7088,Z2610,Z2610⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R (R Z4967 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1982,(R (R Z6398 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7452 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4079 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,Z5267,Z1328,Z1328⟩,⟨(R u42 Z2138 42),Z6719,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2944 121),Z7699,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4510,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u86 Z1531 86),Z5662,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2406,Z6961,Z2406,Z2406⟩,⟨Z3341,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z978 4),(R Z4790 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z6062,Z1813,Z1813⟩,⟨Z2663,(R (R Z7136 u64 64) u128 128),Z2663,Z2663⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4854 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z7242,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5007 u15 15) u79 79),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2029 u111 111),Z6498,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2833 117),Z7520,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4120 u15 15) u79 79),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u27 Z1367 27),Z5362,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2215,Z6781,Z2215,Z2215⟩,⟨(R u121 Z3036 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4663,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1646 96),Z5749,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3753,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4893 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6266,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2715,(R (R Z7292 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R Z303 u15 15),(R Z3985 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5043 u15 15) u79 79),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2059,(R (R Z6597 u64 64) u128 128),Z2059,Z2059⟩,⟨(R Z2885 u64 64),(R Z7594 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4266,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),Z5411,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u42 Z2245 42),(R (R Z6847 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3099 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z879,Z4708,Z879,Z879⟩,⟨Z1712,Z5847,Z1712,Z1712⟩,⟨(R Z2581 u58 58),(R (R Z7067 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1128 86),(R (R Z4934 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1964,Z6342,Z1964,Z1964⟩,⟨(R u117 Z2741 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4047 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,Z5228,Z1302,Z1302⟩,⟨Z2080,(R Z6673 u46 46),Z2080,Z2080⟩,⟨(R u57 Z2927 57),Z7660,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u125 125),Z5567,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2292 u106 106),Z6899,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z940,(R (R (R Z4750 u15 15) u78 78) u79 79),Z940,Z940⟩,⟨Z1787,Z5986,Z1787,Z1787⟩,⟨Z2634,(R (R Z7106 u64 64) u128 128),Z2634,Z2634⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1166,(R (R Z4973 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1995,Z6414,Z1995,Z1995⟩,⟨(R u117 Z2782 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R (R Z4088 u15 15) u79 79),Z387,Z387⟩,⟨Z1335,Z5284,Z1335,Z1335⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6733,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2981 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z655,Z4552,Z655,Z655⟩,⟨(R u27 Z1566 27),Z5693,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6976,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3355⟩,⟨⟨(R u4 Z986 4),(R Z4795 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6101,Z1818,Z1818⟩,⟨Z2668,(R Z7155 u111 111),Z2668,Z2668⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z4823 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R (R Z7167 u46 46) u111 111),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z174 68),Z3858,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,(R (R Z4991 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2007,(R (R Z6446 u64 64) u128 128),Z2007,Z2007⟩,⟨Z2806,(R (R Z7478 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4103 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5299,Z1340,Z1340⟩,⟨Z2191,Z6741,Z2191,Z2191⟩,⟨(R u57 Z3002 57),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z664,Z4600,Z664,Z664⟩,⟨(R u96 Z1588 96),Z5701,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2461,(R (R Z6991 u64 64) u128 128),Z2461,Z2461⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4871 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,Z6194,Z1871,Z1871⟩,⟨Z2699,Z7252,Z2699,Z2699⟩⟩,⟨⟨Z237,Z3881,Z237,Z237⟩,⟨(R u96 Z1216 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2036,(R (R Z6530 u64 64) u128 128),Z2036,Z2036⟩,⟨(R u117 Z2844 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4217,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1403 27),Z5389,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2225,(R Z6790 u111 111),Z2225,Z2225⟩,⟨Z3072,(R (R Z7763 u46 46) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),Z4682,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5802,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2506 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4900 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1945 u46 46),Z6294,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2722 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4001 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z5050 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2066,Z6630,Z2066,Z2066⟩,⟨Z2904,(R (R Z7617 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),Z4289,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u61 61),Z5528,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2267,(R (R Z6868 u64 64) u128 128),Z2267,Z2267⟩,⟨(R Z3104 u128 128),Z7803,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u86 Z895 86),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1741,Z5861,Z1741,Z1741⟩,⟨Z2601,Z7076,Z2601,Z2601⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R (R Z4943 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z7429,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4058 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,Z5247,Z1315,Z1315⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2933 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4406,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1506,Z5576,Z1506,Z1506⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6930,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7836 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z966,(R Z4777 u78 78),Z966,Z966⟩,⟨Z1794,Z6010,Z1794,Z1794⟩,⟨Z2646,(R (R Z7127 u64 64) u128 128),Z2646,Z2646⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z4842 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z6146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R (R Z7172 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z181 1),Z3862,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1181,(R (R Z4997 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2016,Z6470,Z2016,Z2016⟩,⟨(R u53 Z2810 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4108 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1346 27),Z5309,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2200,(R (R Z6747 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7740 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4611,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1634 96),Z5718,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z4883 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R Z6218 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2704,(R (R Z7264 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R Z251 u22 22),Z3885,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1221 86),(R (R Z5028 u15 15) u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2046,Z6550,Z2046,Z2046⟩,⟨(R u117 Z2848 117),(R Z7574 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z493,Z4238,Z493,Z493⟩,⟨(R u96 Z1431 96),Z5402,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2237 u111 111),Z6823,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3076 u58 58),(R (R Z7768 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u65 Z843 65),Z4691,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5813,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7042,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z4925 u15 15) u79 79),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1951,Z6310,Z1951,Z1951⟩,⟨(R u53 Z2729 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4016 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),Z5194,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,Z6646,Z2071,Z2071⟩,⟨(R Z2909 u128 128),(R (R (R Z7631 u64 64) u111 111) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4298,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1474,Z5536,Z1474,Z1474⟩,⟨Z2276,(R Z6879 u46 46),Z2276,Z2276⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7810,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z905,(R (R (R Z4740 u15 15) u78 78) u79 79),Z905,Z905⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨Z2607,(R (R Z7081 u64 64) u128 128),Z2607,Z2607⟩,Z3517⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,(R (R Z4948 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z7448,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4073 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,Z5261,Z1325,Z1325⟩,⟨(R u121 Z2125 121),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4490,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5658,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6945 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3331,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z970,(R Z4783 u78 78),Z970,Z970⟩,⟨Z1803,(R (R Z6026 u64 64) u128 128),Z1803,Z1803⟩,⟨Z2659,(R Z7133 u46 46),Z2659,Z2659⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R Z4848 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z6158 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,Z7221,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R (R Z5003 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2026,(R (R Z6489 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z7510,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R (R Z4117 u15 15) u79 79),Z436,Z436⟩,⟨(R u27 Z1353 27),Z5339,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2210,Z6770,Z2210,Z2210⟩,⟨(R u121 Z3026 121),Z7748,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4650,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1640 96),Z5735,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2493,Z7009,Z2493,Z2493⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1105 86),(R Z4889 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1909 117),Z6234,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2710,(R (R Z7286 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2056,Z6578,Z2056,Z2056⟩,⟨(R Z2880 u64 64),Z7586,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4257,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1436,Z5407,Z1436,Z1436⟩,⟨(R Z2241 u111 111),Z6843,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3092,(R (R Z7790 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z859,Z4698,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5842,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7058,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1125 86),(R (R Z4931 u15 15) u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1961,Z6330,Z1961,Z1961⟩,⟨(R u117 Z2737 117),(R (R Z7392 u46 46) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4034 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1291,Z5207,Z1291,Z1291⟩,⟨Z2077,Z6666,Z2077,Z2077⟩,⟨(R u57 Z2921 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4310,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,Z5556,Z1485,Z1485⟩,⟨(R Z2289 u106 106),Z6886,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7817 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z926 27),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨Z2611,(R Z7091 u46 46),Z2611,Z2611⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1162,(R (R Z4968 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4080 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,Z5278,Z1330,Z1330⟩,⟨(R u42 Z2140 42),Z6725,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7704 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4512,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5675,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2407,(R Z6967 u46 46),Z2407,Z2407⟩,⟨Z3351,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z980 4),(R Z4792 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6078,Z1814,Z1814⟩,⟨Z2665,(R (R Z7144 u64 64) u128 128),Z2665,Z2665⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),(R Z4855 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u68 Z1860 68),Z6174,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,Z7243,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1211 86),(R (R Z5008 u15 15) u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z7522,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u42 Z459 42),Z4189,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1394,Z5364,Z1394,Z1394⟩,⟨Z2217,Z6783,Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z7756 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4670,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1649 96),Z5751,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2502 u111 111),(R (R Z7021 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3754,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),(R Z4894 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6270,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2716,Z7297,Z2716,Z2716⟩⟩,⟨⟨(R Z306 u15 15),(R Z3986 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5044 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,(R (R Z6598 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2891,(R (R Z7596 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z546,Z4269,Z546,Z546⟩,⟨Z1447,Z5412,Z1447,Z1447⟩,⟨Z2248,(R (R Z6855 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3100 u128 128),Z7797,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z885 u22 22),Z4717,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u42 Z1723 42),Z5851,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2582 u58 58),Z7071,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3793,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R (R Z4936 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1965,(R (R Z6345 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u117 Z2742 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4048 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5229,Z1305,Z1305⟩,⟨Z2081,(R Z6674 u46 46),Z2081,Z2081⟩,⟨(R u57 Z2928 57),Z7665,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4397,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u125 125),Z5568,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2293,(R (R Z6900 u64 64) u128 128),Z2293,Z2293⟩,⟨(R Z3237 u61 61),(R (R (R Z7831 u64 64) u111 111) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z944,(R Z4768 u78 78),Z944,Z944⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨Z2635,Z7113,Z2635,Z2635⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1169,(R (R Z4974 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1998,Z6422,Z1998,Z1998⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7468,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4096 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5292,Z1336,Z1336⟩,⟨(R (R u42 Z2160 42) u58 58),Z6734,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7724 u111 111),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z657,Z4593,Z657,Z657⟩,⟨Z1568,Z5694,Z1568,Z1568⟩,⟨(R (R Z2425 u15 15) u45 45),(R Z6978 u46 46),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,Z3357⟩,⟨⟨(R u4 Z987 4),(R Z4798 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R (R Z7157 u64 64) u128 128),Z2669,Z2669⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z4825 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z7168 u46 46),Z2677,Z2677⟩⟩,⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1178,(R (R Z4993 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2009,Z6450,Z2009,Z2009⟩,⟨(R u53 Z2807 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4104 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1342 27),Z5302,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2194,Z6742,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7732 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4604,Z666,Z666⟩,⟨Z1594,Z5702,Z1594,Z1594⟩,⟨Z2463,Z6992,Z2463,Z2463⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z4872 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z6206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,(R Z7254 u111 111),Z2700,Z2700⟩⟩,⟨⟨Z243,Z3882,Z243,Z243⟩,⟨(R u96 Z1217 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2038,Z6534,Z2038,Z2038⟩,⟨(R u117 Z2845 117),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4219,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1404 27),Z5397,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2230,(R (R Z6792 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7764 u46 46),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5806,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3762,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),(R Z4902 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1948 u46 46),Z6298,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4002 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5051 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z6634,Z2067,Z2067⟩,⟨(R Z2906 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4290,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u61 61),Z5531,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2273,(R (R Z6873 u64 64) u128 128),Z2273,Z2273⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7805 u111 111),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1744,Z5863,Z1744,Z1744⟩,⟨Z2602,Z7077,Z2602,Z2602⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3803,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1151,(R (R Z4945 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1972,Z6362,Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4060 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5252,Z1316,Z1316⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2934 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4410,Z595,Z595⟩,⟨(R u62 Z1507 62),Z5583,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6931 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4778 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1796,(R Z6014 u46 46),Z1796,Z1796⟩,⟨Z2647,Z7128,Z2647,Z2647⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z4843 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z6150,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,Z7191,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z186 1),Z3863,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R (R Z4998 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2022,Z6474,Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4109 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1347 27),Z5311,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2202,(R (R Z6763 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u57 Z3013 57),Z7742,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨(R u96 Z1635 96),Z5719,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2479 u64 64),(R Z7005 u46 46),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z4884 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z6222 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R (R Z7271 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R Z254 u22 22),Z3886,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5036 u15 15) u79 79),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2050,Z6562,Z2050,Z2050⟩,⟨Z2857,Z7576,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z509 27),Z4242,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u96 Z1432 96),Z5403,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2238 u111 111),Z6824,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4692,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5815,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7048,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z4926 u15 15) u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1954,Z6314,Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z7386,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,(R Z4025 u78 78),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5201,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,(R (R Z6650 u64 64) u128 128),Z2072,Z2072⟩,⟨(R Z2910 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4302,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,Z5541,Z1476,Z1476⟩,⟨Z2278,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2278,Z2278⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7811 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u86 Z908 86),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1762 u106 106),Z5958,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,Z7086,Z2608,Z2608⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R (R Z4949 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1976,Z6381,Z1976,Z1976⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7449 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4076 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5262,Z1326,Z1326⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2942 121),Z7688,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4492,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 Z1527 96),Z5659,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u109 Z2376 109),Z6957,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3335,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z973 4),(R Z4787 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z6042,Z1805,Z1805⟩,⟨Z2660,(R Z7134 u111 111),Z2660,Z2660⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z4852 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1854 68),Z6162,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,(R (R Z7226 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5005 u15 15) u79 79),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2027 u111 111),(R (R Z6490 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2821 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R (R Z4118 u15 15) u79 79),Z440,Z440⟩,⟨(R u27 Z1358 27),Z5352,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2212,(R Z6775 u46 46),Z2212,Z2212⟩,⟨(R u121 Z3027 121),Z7749,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4651,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z5746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2495,Z7010,Z2495,Z2495⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1107 86),(R Z4890 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6250,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2713,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z291,(R Z3982 u78 78),Z291,Z291⟩,⟨(R u96 Z1228 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2057,Z6581,Z2057,Z2057⟩,⟨(R Z2881 u64 64),(R (R Z7587 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4258,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1438 96),Z5408,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,(R Z6844 u46 46),Z2242,Z2242⟩,⟨Z3094,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z864,Z4699,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5843,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7059,Z2560,Z2560⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3786,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1126 86),(R (R Z4932 u15 15) u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1962,(R Z6334 u46 46),Z1962,Z1962⟩,⟨(R u117 Z2738 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4039 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z5223,Z1299,Z1299⟩,⟨Z2078,(R (R Z6669 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u57 Z2922 57),(R Z7656 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4311,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z5558,Z1487,Z1487⟩,⟨(R Z2290 u106 106),(R Z6897 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7822 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z932 27),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1771,Z5974,Z1771,Z1771⟩,⟨Z2613,(R (R Z7094 u64 64) u128 128),Z2613,Z2613⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,(R (R Z4970 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1986,Z6406,Z1986,Z1986⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7461,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4085 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,Z5280,Z1331,Z1331⟩,⟨(R u42 Z2151 42),(R (R Z6730 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2974 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z653,Z4540,Z653,Z653⟩,⟨Z1553,Z5679,Z1553,Z1553⟩,⟨Z2409,Z6969,Z2409,Z2409⟩,⟨Z3352,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z982 4),(R Z4793 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨Z2666,Z7145,Z2666,Z2666⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4858 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1862 68),Z6182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,(R (R Z7247 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1212 86),(R (R Z5009 u15 15) u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2032,Z6510,Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z461,Z4190,Z461,Z461⟩,⟨(R u27 Z1396 27),Z5367,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2219,Z6784,Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R (R Z7758 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4674,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1653 96),Z5797,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),(R Z4895 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨Z2717,Z7298,Z2717,Z2717⟩⟩,⟨⟨Z311,(R Z3988 u78 78),Z311,Z311⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5046 u15 15) u79 79),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2061,Z6606,Z2061,Z2061⟩,⟨Z2895,Z7599,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),Z4270,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,Z5414,Z1450,Z1450⟩,⟨(R u42 Z2253 42),(R Z6859 u46 46),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3101 u128 128),(R Z7800 u111 111),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z887 u22 22),Z4718,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u42 Z1726 42),Z5854,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2585 u58 58),Z7072,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3473⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R (R Z4938 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1966,(R (R Z6346 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2744 117),Z7418,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4054 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1310 u58 58),Z5231,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2082,(R Z6678 u111 111),Z2082,Z2082⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7666 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),Z4398,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u125 125),Z5571,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2294 u106 106),Z6904,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7832 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z950,(R Z4772 u78 78),Z950,Z950⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨Z2637,(R Z7114 u46 46),Z2637,Z2637⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,(R (R Z4975 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2000,Z6426,Z2000,Z2000⟩,⟨(R u117 Z2785 117),Z7472,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4097 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5293,Z1337,Z1337⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6738,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z2999,(R (R Z7726 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z658,Z4595,Z658,Z658⟩,⟨(R u27 Z1571 27),Z5695,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2426 u15 15),Z6980,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3359⟩,⟨⟨(R u4 Z989 4),(R Z4819 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R Z7160 u111 111),Z2671,Z2671⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35092 ok35092)
