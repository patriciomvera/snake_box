import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s26308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 13690847308) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 120955674787852) (lf 13758980291) (lf 13758980291)) (lf 7584210991)) (node (node (lf 9597722763) (lf 1026922978682372154) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 8486484176279750525014) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 999907978860085268) (lf 48934106488855) (lf 48934106488855)) (lf 16980549861)) (node (node (lf 7748434236364146507923) (lf 9297969756748374245422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1022435872601735188) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269373654) (lf 855780696961450016) (lf 123160269373654) (lf 123160269373654)) (lf 3514795)) (node (node (lf 14832377997) (lf 9298167918430513791028) (lf 14832377997) (lf 14832377997)) (node (lf 5570617411) (lf 1044959919260631078) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243941) (lf 972881984928546864) (lf 62129454243941) (lf 62129454243941)) (lf 3195205))) (node (node (node (lf 1204363) (lf 819750798753185838) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 1026932873683042380) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 6789095451536813932558) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488242360368)) (node (node (lf 13758472331) (lf 126452897726542) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 1080987064327864416) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 7969714098252183502870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023657)) (node (node (lf 118209782161559) (lf 123156980039726) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 124809469149206) (lf 1515577) (lf 1515577)) (node (lf 15101321377) (lf 120959031050272) (lf 15101321377) (lf 15101321377)) (lf 3211535)) (node (node (lf 270361) (lf 123157516910646) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 1044959920468590648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 122058542874680) (lf 15638241449) (lf 15638241449)) (lf 3244369))) (node (node (node (lf 122887) (lf 837768495663366196) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 1135030259721961550) (lf 11745452171) (lf 11745452171)) (node (lf 44535523155985) (lf 7305658328797149446158) (lf 44535523155985) (lf 44535523155985)) (lf 958563)) (node (node (lf 3288473615) (lf 15435874309) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1022431474018287628) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 999906879482658838) (lf 1794139) (lf 1794139)) (lf 1108019664322756792)) (node (node (lf 5972959257) (lf 9297978767246163886132) (lf 5972959257) (lf 5972959257)) (node (lf 11585104750433446281242) (lf 1022407286104293408) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1859779) (lf 1044956070567280672) (lf 1859779) (lf 1859779)) (lf 3227941)) (node (node (lf 8338730055520019054755) (lf 112162668904506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1022431477776384068) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 122060286918716) (lf 1941731) (lf 1941731)) (lf 3375457))) (node (node (node (lf 1384583) (lf 12214255621) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653896) (lf 7969669061156398088212) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2023651)) (node (node (lf 14027071633) (lf 1135024762163740677) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 1022425976594284558) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 792718200839471130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1720444884832141422)) (node (node (lf 50031738707979) (lf 1035926877187457076) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015844192430) (lf 124807321780260) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892455) (lf 7969930279830390702118) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 56628540153895) (lf 8043744288718243676218) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 15235530972) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 1044957173300133968) (lf 7584194637) (lf 7584194637)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 119860458373196) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 122060555780108) (lf 14698504331) (lf 14698504331)) (lf 8523735119)) (node (node (lf 10403045515) (lf 13690830853) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 9298185951520720978006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881991) (lf 6789095455934860443670) (lf 122610110881991) (lf 122610110881991)) (lf 8523800679)) (node (node (lf 10182836929063844724740) (lf 9297996778346138517550) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 1022401787874983958) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 855785095008026656) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 120957017735316) (lf 9298239976024551850036) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624729795) (lf 1022424879364341808) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 999907980739133488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162439))) (node (node (node (lf 1597587) (lf 95666571952174) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1135019264740130892) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 999883789201260558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194289)) (node (node (lf 1171471) (lf 14362001413) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1022398488668962828) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 990882088041611286) (lf 1777753) (lf 1777753)) (lf 16577798329)) (node (node (lf 7896026202252887867526) (lf 9298122879135705120814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 1022407285701640218) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305041) (lf 990899680899006496) (lf 15101305041) (lf 15101305041)) (lf 3277077)) (node (node (lf 6509830161) (lf 12214845494) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 124808529051708) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 107764890763324) (lf 909421) (lf 909421)) (lf 3211609))) (node (node (node (lf 1171591) (lf 12080021509) (lf 1171591) (lf 1171591)) (node (lf 11879669901) (lf 1135033558256894030) (lf 11879669901) (lf 11879669901)) (node (lf 62127843418185) (lf 855785093800067086) (lf 62127843418185) (lf 62127843418185)) (lf 974931)) (node (node (lf 5435957261) (lf 16107217008) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 1044959917515800588) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388194831515674) (lf 999917874599100438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007675)) (node (node (lf 12416393367) (lf 8043618184630142189620) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 124805307662368) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 7674674287159932289060) (lf 57731139018789) (lf 57731139018789)) (lf 3211559)) (node (node (lf 10773132748219717271556) (lf 12482887738) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575462789254) (lf 1044959921273897028) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 122059750883408) (lf 1958115) (lf 1958115)) (lf 3514795))) (node (node (node (lf 1253521) (lf 1008906381149601846) (lf 1253521) (lf 1253521)) (node (lf 11142328842871013457958) (lf 126458870415456) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1080987069898621072) (lf 990879888884105236) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056403)) (node (node (lf 1812111379) (lf 1135026961187028999) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1044959917650018318) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 936853186433122330) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1720444884832141422)) (node (node (lf 14698111115) (lf 119858847760436) (lf 14698111115) (lf 14698111115)) (node (lf 12819284142) (lf 124809335046180) (lf 12819284142) (lf 12819284142)) (node (lf 108203214782563297027211302) (lf 855785096081768496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955)) (node (node (lf 88859811120682653817520134) (lf 9298122885732774887482) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 7674485122781442850828) (lf 15638012103) (lf 15638012103)) (lf 16175177957) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 131955086458956) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 6493929531958414721038) (lf 44535388872717) (lf 44535388872717)) (lf 16175194287)) (node (node (lf 13624369291) (lf 1026932874287022156) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 9298167939321234718810) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 999883789738131478) (lf 122609976631495) (lf 122609976631495)) (lf 7986798647)) (node (node (lf 12147957909) (lf 918829989951537198) (lf 12147957909) (lf 12147957909)) (node (lf 135802505322647) (lf 1022418280549646358) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556703776) (lf 999900283083882528) (lf 193520556703776) (lf 193520556703776)) (lf 3326217)) (node (node (lf 2214813719) (lf 9297996782744185028662) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 1044959919931719728) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 1044956071641022512) (lf 16175145191) (lf 16175145191)) (lf 3375437))) (node (node (node (lf 172037) (lf 1026916381478387758) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 16107044942) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 855771899660337166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177905)) (node (node (lf 81605370723237347941498886) (lf 14630838362) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 1022407284762116108) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210438467608) (lf 999895884366217238) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2007225)) (node (node (lf 1677910037) (lf 8855446057362144362542) (lf 1677910037) (lf 1677910037)) (node (lf 12416639145) (lf 124804905009178) (lf 12416639145) (lf 12416639145)) (node (lf 123709622460577) (lf 8560181050895361425440) (lf 123709622460577) (lf 123709622460577)) (lf 3211543)) (node (node (lf 1335331) (lf 8265123229802647207990) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 127558583386172) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007727) (lf 14765506620) (lf 1007727) (lf 1007727)) (lf 3342681))) (node (node (node (lf 204817) (lf 1026919680147488820) (lf 204817) (lf 204817)) (node (lf 15906250893) (lf 125358687682646) (lf 15906250893) (lf 15906250893)) (node (lf 101553901350691461164236816) (lf 120959030902798) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 679987)) (node (node (lf 9731956877) (lf 16912539772) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1022405085873045518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610379350171) (lf 6125039693076896153626) (lf 122610379350171) (lf 122610379350171)) (lf 2072701)) (node (node (lf 14563877013) (lf 9297996781644673400884) (lf 14563877013) (lf 14563877013)) (node (lf 1126002723126591642) (lf 1022431475360464928) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076771388835266596) (lf 120959031083044) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440943)) (node (node (lf 12148056227) (lf 117660227125306) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 1044959921408114758) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 127558114328680) (lf 1859755) (lf 1859755)) (lf 3424615))) (node (node (node (lf 1646745) (lf 1135007170581987382) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 131956697071716) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 990888684977258516) (lf 6107586627) (lf 6107586627)) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 1080989263955099748) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1022408384810631188) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1044957169676255258) (lf 16980353243) (lf 16980353243)) (lf 16913400032)) (node (node (lf 10805797013) (lf 138550545711156) (lf 10805797013) (lf 10805797013)) (node (lf 4094042145) (lf 1022418281623388198) (lf 4094042145) (lf 4094042145)) (node (lf 128108608413863) (lf 104465416290352) (lf 128108608413863) (lf 128108608413863)) (lf 3244349)) (node (node (lf 127005338427555) (lf 981886981804605498) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 999881590043754508) (lf 14564335817) (lf 14564335817)) (lf 15906676941) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 8412724216084984234060) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 7305586271203111387150) (lf 121510062301387) (lf 121510062301387)) (lf 62129454063665)) (node (node (lf 9887797105876965343236) (lf 1105998) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 9298194960918998990938) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976533143) (lf 855771900197208086) (lf 122609976533143) (lf 122609976533143)) (lf 2023607)) (node (node (lf 3691175955) (lf 1135002771931119662) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 1022425977131155478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321433) (lf 120957016965152) (lf 15101321433) (lf 15101321433)) (lf 3260685)) (node (node (lf 157232310468630) (lf 1135007169977630774) (lf 157232310468630) (lf 157232310468630)) (node (lf 125907571876035) (lf 1022431476971077688) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145189) (lf 122058139205688) (lf 16175145189) (lf 16175145189)) (lf 3440975))) (node (node (node (lf 1220741) (lf 1135002772535476270) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 1135026961187029070) (lf 1532075) (lf 1532075)) (node (lf 12322920480632667160590) (lf 990879888481452046) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132506789224625)) (node (node (lf 95667109314694) (lf 15033491552) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550856883) (lf 124803965485068) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 122055857504278) (lf 14564384921) (lf 14564384921)) (lf 1908953)) (node (node (lf 2214797333) (lf 1026916381008625710) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 1022431474957811738) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 990910676015448096) (lf 827491) (lf 827491)) (lf 3490079)) (node (node (lf 11476967587) (lf 1008906380545622070) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 15235530942) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 122059078811708) (lf 811051) (lf 811051)) (lf 3473755))) (node (node (node (lf 598057) (lf 1135006071204577332) (lf 598057) (lf 598057)) (node (lf 1062946280492531852) (lf 14362329174) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 123709085556881) (lf 122060555796494) (lf 123709085556881) (lf 123709085556881)) (lf 2007267)) (node (node (lf 10805715085) (lf 1106046) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 124804099702798) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066955) (lf 7305631313796454940698) (lf 122610245066955) (lf 122610245066955)) (lf 1711436586065690684)) (node (node (lf 1269787) (lf 8855355988668131672116) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1044959918857977888) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 990888686185218086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359031)) (node (node (lf 15369314469) (lf 126456320278586) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 1044959922079203408) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 999917877820325958) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3309929))) (node (node (node (lf 1006739467) (lf 12482723845) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 15436071014) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569923) (lf 104463537242132) (lf 14698569923) (lf 14698569923)) (lf 7852564533)) (node (node (lf 12013723795) (lf 126452897923174) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 124807321649172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1135030266232520908) (lf 7969741125347505913888) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260675)) (node (node (lf 14832328853) (lf 8412697181293080428596) (lf 14832328853) (lf 14832328853)) (node (lf 175925887369248) (lf 1022425978204897318) (lf 175925887369248) (lf 175925887369248)) (node (lf 8781695141208057757862) (lf 972874282441343024) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408193)) (node (node (lf 8486285992611741450374) (lf 9298185936127558189114) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 999887087601975308) (lf 1663051) (lf 1663051)) (lf 1941709) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 1026932871938031692) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 7969885229540465754124) (lf 14698520779) (lf 14698520779)) (lf 8523735143)) (node (node (lf 10403029131) (lf 1080966174210916410) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9298140915524447191126) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788950) (lf 999913476418306068) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16980549813)) (node (node (lf 1220629) (lf 9297978763947629002798) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 124809334915092) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034212570) (lf 7674638256163890004000) (lf 15034212570) (lf 15034212570)) (lf 3547567)) (node (node (lf 14832279693) (lf 8855464075059188760628) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 1022418282294476848) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 120959031181360) (lf 62129454243913) (lf 62129454243913)) (lf 3227973))) (node (node (node (lf 1335435) (lf 837765197128482862) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 1035940072937799756) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 855768601125404686) (lf 121510062301325) (lf 121510062301325)) (lf 13577312604388730732592)) (node (node (lf 1187981) (lf 131950455947342) (lf 1187981) (lf 1187981)) (node (lf 16174686353) (lf 1035953267077333092) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 990879889018322966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023641)) (node (node (lf 118209782145171) (lf 138550143057966) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 138003608682518) (lf 3825655861) (lf 3825655861)) (node (lf 123709890961617) (lf 122058542678048) (lf 123709890961617) (lf 123709890961617)) (lf 3178773)) (node (node (lf 270353) (lf 125356540198966) (lf 270353) (lf 270353)) (node (lf 1026930679425286276) (lf 15235268668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 999913478834225208) (lf 16175145161) (lf 16175145161)) (lf 3342673))) (node (node (node (lf 188423) (lf 837768495797583924) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 123153758814286) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434569) (lf 792711603769704462) (lf 62127843434569) (lf 62127843434569)) (lf 958547)) (node (node (lf 5435957263) (lf 15436128358) (lf 5435957263) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 1022435872064864268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558312547387064394) (lf 999907978994302998) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1024123)) (node (node (lf 5973155865) (lf 837768491972378676) (lf 5973155865) (lf 5973155865)) (node (lf 11585104750433446215706) (lf 1022408385615937568) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1859747) (lf 1044957170078908448) (lf 1859747) (lf 1859747)) (lf 3260709)) (node (node (lf 1351717) (lf 8265060181606887161914) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 1022435875822960708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 14899970108) (lf 2056429) (lf 2056429)) (lf 3408225))) (node (node (node (lf 1646727) (lf 12214902838) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 138553095848026) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229187940496) (lf 990874391325884436) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023635)) (node (node (lf 14027202705) (lf 117656804900950) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 1022431474152505358) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 999895884634652698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1720444884832141422)) (node (node (lf 12550627475) (lf 1135006070466002996) (lf 12550627475) (lf 12550627475)) (node (lf 105015844192430) (lf 1022424878559035428) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731273252903) (lf 999913477626265638) (lf 57731273252903) (lf 57731273252903)) (lf 3309881)) (node (node (lf 56628540203047) (lf 8265105217603160948794) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 127558584336488) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 122060556402776) (lf 8389501029) (lf 8389501029)) (lf 3506539)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 123158993305676) (lf 3825541157) (lf 3825541157)) (node (lf 981896882577490058) (lf 999880490666328078) (lf 981896882577490058) (lf 981896882577490058)) (lf 8523735087)) (node (node (lf 11476787339) (lf 13691297868) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1026938371241181270) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 855768601662275606) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 1243022086067363844) (lf 918829986730311726) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 105015642841239) (lf 1022405086409916438) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 7674674284960909033504) (lf 53332287299617) (lf 53332287299617)) (lf 3227913)) (node (node (lf 120957017735308) (lf 1135006070600597556) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161600707) (lf 1022431476434206768) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 999913478297354288) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211591))) (node (node (node (lf 1597603) (lf 11677319173) (lf 1597603) (lf 1597603)) (node (lf 3154468899) (lf 14630469710) (lf 3154468899) (lf 3154468899)) (node (lf 8707800064226900869260) (lf 6125039686479826386958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507191877809)) (node (node (lf 5301739535) (lf 14362402902) (lf 5301739535) (lf 5301739535)) (node (lf 3959857203) (lf 1022399588180606988) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 999890386807996438) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16577667257)) (node (node (lf 963870386017198214) (lf 8265123225404600696878) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974313) (lf 1022408385213284378) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709890896033) (lf 8560172043696106668064) (lf 123709890896033) (lf 123709890896033)) (lf 3293461)) (node (node (lf 15100813465) (lf 8043744286519220420662) (lf 15100813465) (lf 15100813465)) (node (lf 47834058006599) (lf 124809065988156) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 108864402407484) (lf 893003) (lf 893003)) (lf 3227993))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (node (lf 11476967565) (lf 1135039055815114830) (lf 11476967565) (lf 11476967565)) (node (lf 62128917192781) (lf 999900281875922958) (lf 62128917192781) (lf 62128917192781)) (lf 974899)) (node (node (lf 3288604689) (lf 16107233392) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 1022398488803180558) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 122060555862038) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2072827)) (node (node (lf 14563877015) (lf 8264979113515059462196) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998078634) (lf 124807321747488) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280644) (lf 104464610983972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943)) (node (node (lf 10773348921001831055364) (lf 1008908577555464250) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 1022431477910601798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958091) (lf 120960776126552) (lf 1958091) (lf 1958091)) (lf 3424613))) (node (node (node (lf 1384593) (lf 1035927978913873974) (lf 1384593) (lf 1384593)) (node (lf 11142328842871013457934) (lf 131956428636256) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8855446076609772716176) (lf 999887088138846228) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859795)) (node (node (lf 5570207763) (lf 1035951068658057312) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 1022401787740766228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890977997) (lf 122058542628890) (lf 123709890977997) (lf 123709890977997)) (lf 2072817)) (node (node (lf 14698373275) (lf 123157382692916) (lf 14698373275) (lf 14698373275)) (node (lf 105015844192430) (lf 124809469263908) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407277777063) (lf 7674674293757002055728) (lf 131407277777063) (lf 131407277777063)) (lf 3473723)) (node (node (lf 88859811120685952419553286) (lf 963872583295090746) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 7231790286609372577804) (lf 14027399365) (lf 14027399365)) (lf 16175177933) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 138552156323916) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 6789077437138304417806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16040911023)) (node (node (lf 7453250302387237781643) (lf 1080976068271767559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1008926171754922074) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631447) (lf 6125039690877872898070) (lf 122609976631447) (lf 122609976631447)) (lf 7986667575)) (node (node (lf 810731505810817156) (lf 11677581358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 124804636573718) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321437) (lf 8560118000500578123808) (lf 15101321437) (lf 15101321437)) (lf 3178765)) (node (node (lf 2214813711) (lf 112162400469046) (lf 2214813711) (lf 2214813711)) (node (lf 55530505150531) (lf 124806918275128) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789404873) (lf 104465953161272) (lf 132506789404873) (lf 132506789404873)) (lf 3440973))) (node (node (node (lf 303109) (lf 1026916381612605486) (lf 303109) (lf 303109)) (node (lf 10994520702000933650442) (lf 16912449614) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523106831) (lf 7305631307199385174030) (lf 44535523106831) (lf 44535523106831)) (lf 132507057660081)) (node (node (lf 783705509597364358) (lf 15033171973) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 1022408384273760268) (lf 12550840499) (lf 12550840499)) (node (lf 1549291054346862616) (lf 999900282412793878) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 16443580633)) (node (node (lf 2214797335) (lf 9298167915131978907694) (lf 2214797335) (lf 2214797335)) (node (lf 12416639129) (lf 124807321698330) (lf 12416639129) (lf 12416639129)) (node (lf 15101272225) (lf 990906277968871456) (lf 15101272225) (lf 15101272225)) (lf 3227927)) (node (node (lf 2617548835) (lf 8412697182392592056374) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 124807724646468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 14899724348) (lf 909387) (lf 909387)) (lf 3359067))) (node (node (node (lf 335889) (lf 1035926879402246196) (lf 335889) (lf 335889)) (node (lf 15906152589) (lf 126458199326806) (lf 15906152589) (lf 15906152589)) (node (lf 123709085556937) (lf 122058542530574) (lf 123709085556937) (lf 123709085556937)) (lf 111830139851395718072385586)) (node (node (lf 10805715087) (lf 1032197) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 1022407284896333838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733439179) (lf 6493974574551758274586) (lf 121510733439179) (lf 121510733439179)) (lf 1711436586065756268)) (node (node (lf 12416458905) (lf 837768495193604148) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 1022435873407041568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644005) (lf 122058542710820) (lf 134705812644005) (lf 134705812644005)) (lf 3457327)) (node (node (lf 15369281699) (lf 119859250413626) (lf 15369281699) (lf 15369281699)) (node (lf 5973286983) (lf 1022435876628267088) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 127558248546408) (lf 2056395) (lf 2056395)) (lf 3457383))) (node (node (node (lf 1646761) (lf 1135007169977434119) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 138553766936676) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 7674674278363839266836) (lf 14698602707) (lf 14698602707)) (lf 2007157)) (node (node (lf 12013707411) (lf 1135032459483644004) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1022413882368851988) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305037) (lf 6789149504627947126816) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 10805797005) (lf 12080627764) (lf 10805797005) (lf 10805797005)) (node (lf 3825606689) (lf 124805710315558) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 882802288551755824) (lf 131407143297191) (lf 131407143297191)) (lf 3277117)) (node (node (lf 127005875298467) (lf 8412724206189379584058) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 855768600991186956) (lf 15638077641) (lf 15638077641)) (lf 1941733) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 1008918475173527628) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 7674521152677973508110) (lf 121509793849541) (lf 121509793849541)) (lf 13577312605488510992464)) (node (node (lf 1207006482449645572) (lf 117656804573262) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702697) (lf 9298185957018279116896) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068439) (lf 7231844335302459260950) (lf 135804653068439) (lf 135804653068439)) (lf 16577781975)) (node (node (lf 5838921751) (lf 95665967972398) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 1022431474689376278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179297) (lf 122056528592928) (lf 123710025179297) (lf 123710025179297)) (lf 3293453)) (node (node (lf 157232310468622) (lf 100064014483510) (lf 157232310468622) (lf 157232310468622)) (node (lf 125907840311491) (lf 1022435875017654328) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 936853188446388280) (lf 132506789388489) (lf 132506789388489)) (lf 3457359))) (node (node (node (lf 1351813) (lf 1135002772669693998) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 119855223881806) (lf 1400971) (lf 1400971)) (node (lf 1712209) (lf 999887087736193038) (lf 1712209) (lf 1712209)) (lf 16174948529)) (node (node (lf 1187857) (lf 15301640197) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 124807321583628) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 936853186164686870) (lf 15101272265) (lf 15101272265)) (lf 1908921)) (node (node (lf 3825410069) (lf 9298194936729743179822) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1022435873004388378) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 999917875270189088) (lf 843875) (lf 843875)) (lf 3522847)) (node (node (lf 12013838499) (lf 9298194941127789690934) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 16846143678) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 120960238354492) (lf 614443) (lf 614443)) (lf 3490139))) (node (node (node (lf 79791760605869320014184452) (lf 837769595174993974) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 129754184630412) (lf 123159932829786) (lf 129754184630412) (lf 129754184630412)) (node (lf 132505178579089) (lf 1044957168870948878) (lf 132505178579089) (lf 132505178579089)) (lf 2007251)) (node (node (lf 11879456909) (lf 981902375571374166) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 104463134908430) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 7674566195271317061658) (lf 122610245066907) (lf 122610245066907)) (lf 14020088513050675347516)) (node (node (lf 3959644179) (lf 9298077846437966217268) (lf 3959644179) (lf 3959644179)) (node (lf 8389107765) (lf 1022408385884373028) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229092) (lf 104464745201702) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408183)) (node (node (lf 15369412773) (lf 131953878499386) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 124809335472216) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 122060556255302) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 1812045835) (lf 12483338298) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 138554572243056) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 936830091722719252) (lf 14698569875) (lf 14698569875)) (lf 2072821)) (node (node (lf 14161207443) (lf 1135039056553410672) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1022424877485293588) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025195735) (lf 999890387479085088) (lf 123710025195735) (lf 123710025195735)) (lf 3293443)) (node (node (lf 14832328845) (lf 8486484157588052852788) (lf 14832328845) (lf 14832328845)) (node (lf 175925618933792) (lf 1022431475763118118) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076843046387410583718) (lf 120958090706992) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522881)) (node (node (lf 8486322021408760414342) (lf 1026922978078392378) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 792710504258076684) (lf 5302231115) (lf 5302231115)) (lf 7584211047) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 112158642389068) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 7969930265536739541004) (lf 13758980235) (lf 13758980235)) (lf 7449927759)) (node (node (lf 11476770955) (lf 1135009369605242938) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 9298167937122211463254) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419007622332438) (lf 122060555845652) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443547829)) (node (node (lf 10182836929063844724740) (lf 837765193437495342) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 124809469132820) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034212566) (lf 990888685782564896) (lf 15034212566) (lf 15034212566)) (lf 3383707)) (node (node (lf 87971266199692) (lf 9298185932829023305780) (lf 87971266199692) (lf 87971266199692)) (node (lf 13624713411) (lf 124806381404208) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 122058542809136) (lf 62129454227529) (lf 62129454227529)) (lf 3260741))) (node (node (node (lf 1597579) (lf 837765197262700590) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 9298239989218691383372) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 7305604285601620901902) (lf 121509793800333) (lf 121509793800333)) (lf 16175194345)) (node (node (lf 13758505101) (lf 138547525812302) (lf 13758505101) (lf 13758505101)) (node (lf 1080961229026295952) (lf 1135039055949430896) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061472918) (lf 999887088273063958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023609)) (node (node (lf 819738705199775878) (lf 11677974574) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825639465) (lf 1044959918186889238) (lf 3825639465) (lf 3825639465)) (node (lf 15101305049) (lf 7305793446681575456800) (lf 15101305049) (lf 15101305049)) (lf 3195157)) (node (node (lf 794657) (lf 131953610063926) (lf 794657) (lf 794657)) (node (lf 1026932878448541828) (lf 124807723647036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145129) (lf 122060556140600) (lf 16175145129) (lf 16175145129)) (lf 3424599))) (node (node (node (lf 319495) (lf 918833289090400308) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 1135032458745249870) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 990888684574605326) (lf 62128917192783) (lf 62128917192783)) (lf 958515)) (node (node (lf 2214731789) (lf 15436144742) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 124809334849548) (lf 1482805) (lf 1482805)) (node (lf 1558312547387064346) (lf 990906277297782806) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 1040507)) (node (node (lf 10268893333) (lf 102266661453876) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 1022413883174158368) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 792723698397610020) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 55528894275619) (lf 9298077849736501100602) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035937878814244998) (lf 124809335308356) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 122058945577028) (lf 1941707) (lf 1941707)) (lf 3473761))) (node (node (node (lf 1187973) (lf 12214919222) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 14630764634) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823225868432) (lf 6789122476433113088020) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2023603)) (node (node (lf 1204243) (lf 1008926172358901850) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 124809334865934) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029609626) (lf 104463939895322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 210015244730486)) (node (node (lf 14698111123) (lf 98964502855732) (lf 14698111123) (lf 14698111123)) (node (lf 12819316918) (lf 1022431475628900388) (lf 12819316918) (lf 12819316918)) (node (lf 108203214782563847118798918) (lf 122060555993126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035)) (node (node (lf 88858040197222780681601030) (lf 8412679170193105797178) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 5903597691702104670220) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 127558248792168) (lf 7315693645) (lf 7315693645)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 125358016593996) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 5903633721598635327502) (lf 1679437) (lf 1679437)) (lf 7449731119)) (node (node (lf 13624270987) (lf 13691314252) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9298194958719975735382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 7305604289999667413014) (lf 119311441649815) (lf 119311441649815)) (lf 8523800631)) (node (node (lf 10268876947) (lf 112161863598126) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 1022407285433204758) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556769360) (lf 7969822190140798730272) (lf 193520556769360) (lf 193520556769360)) (lf 3260681)) (node (node (lf 120956615032972) (lf 837769591484006454) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161633475) (lf 1022435874480783408) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 990910677089189936) (lf 132506789404901) (lf 132506789404901)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 11678031918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 15033172046) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 6493974567954688507918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177961)) (node (node (lf 5301723147) (lf 14630469637) (lf 5301723147) (lf 5301723147)) (node (lf 3557187619) (lf 1022401787203895308) (lf 3557187619) (lf 3557187619)) (node (lf 1549291054346977304) (lf 792716001816215574) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2007273)) (node (node (lf 963870385950048390) (lf 9298140893534214635566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 1022413882771505178) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304993) (lf 7969885240535582031904) (lf 15101304993) (lf 15101304993)) (lf 3326229)) (node (node (lf 15100813457) (lf 8486466144289054965814) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 15235514428) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 114361960628284) (lf 892971) (lf 892971)) (lf 3277145))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (node (lf 11879620749) (lf 131949851967566) (lf 11879620749) (lf 11879620749)) (node (lf 101553310987325458780586000) (lf 104463134588942) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 811091)) (node (node (lf 5436088337) (lf 16912449541) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 1022399588314824718) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350227) (lf 1044956069896192022) (lf 122610379350227) (lf 122610379350227)) (lf 2056411)) (node (node (lf 10805780629) (lf 8412553066105004310580) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078618) (lf 1022424878290599968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076773038304280612) (lf 936838887815741476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 10773348927599102173188) (lf 1135009369000886330) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1646665) (lf 1022435875957178438) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 122060287754328) (lf 1958059) (lf 1958059)) (lf 3457381))) (node (node (node (lf 1646737) (lf 1080963975187660854) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013425166) (lf 138553498501216) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 7674584206371291693076) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 5570256915) (lf 1135030260460388448) (lf 5570256915) (lf 5570256915)) (node (lf 1098977826827436180) (lf 1022405086275698708) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 999913476820959258) (lf 15101305051) (lf 15101305051)) (lf 2072801)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094107697) (lf 1044959919126413348) (lf 4094107697) (lf 4094107697)) (node (lf 135805324288199) (lf 990893084902883376) (lf 135805324288199) (lf 135805324288199)) (lf 3506491)) (node (node (lf 100616656707747) (lf 8412697184591615311930) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564270277) (lf 999880490532110348) (lf 14564270277) (lf 14564270277)) (lf 1974509) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 13691240524) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 675618013457858574) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 131957436235950)) (node (node (lf 1155085) (lf 112159246762060) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9298185953719744233562) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 6493974572352735019030) (lf 118211661586583) (lf 118211661586583)) (lf 2023655)) (node (node (lf 1237015) (lf 1008901980485697582) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 124807321665558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212065) (lf 104464342548512) (lf 123710025212065) (lf 123710025212065)) (lf 3195149)) (node (node (lf 2214780943) (lf 8043699250522946633782) (lf 2214780943) (lf 2214780943)) (node (lf 11953832472922519257092) (lf 124807321944120) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 936849882932019256) (lf 15638257865) (lf 15638257865)) (lf 3457357))) (node (node (node (lf 565253) (lf 1035923580867362862) (lf 565253) (lf 565253)) (node (lf 1433771) (lf 1032270) (lf 1433771) (lf 1433771)) (node (lf 12322920481182758551622) (lf 7674566188674247294990) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16175145169)) (node (node (lf 79174434898054) (lf 15033475168) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170915) (lf 1022413881831981068) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 104463671459862) (lf 15101272279) (lf 15101272279)) (lf 16443580601)) (node (node (lf 3825410071) (lf 1008901982499110958) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1022424877887946778) (lf 12416622761) (lf 12416622761)) (node (lf 15101206689) (lf 999913477223612448) (lf 15101206689) (lf 15101206689)) (lf 3277079)) (node (node (lf 2886000675) (lf 9298140897932261146678) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 124808529952848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 127556100358204) (lf 909355) (lf 909355)) (lf 3391835))) (node (node (node (lf 598033) (lf 1080962875676033076) (lf 598033) (lf 598033)) (node (lf 96768433094796) (lf 131955757547606) (lf 96768433094796) (lf 96768433094796)) (node (lf 132505178579145) (lf 999913476015652878) (lf 132505178579145) (lf 132505178579145)) (lf 2023669)) (node (node (lf 11879456911) (lf 1089662) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593222676) (lf 1022408384407977998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733439131) (lf 6789122479731647971354) (lf 121510733439131) (lf 121510733439131)) (lf 14020088513050675347516)) (node (node (lf 14563942553) (lf 112162266251316) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 124809335013408) (lf 4094124085) (lf 4094124085)) (node (lf 128108474179749) (lf 122060555976740) (lf 128108474179749) (lf 128108474179749)) (lf 3309873)) (node (node (lf 125906229436579) (lf 123157785346106) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 124809335406672) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 122060556238916) (lf 2056363) (lf 2056363)) (lf 3211625))) (node (node (node (lf 7379454317793767374980) (lf 1135007170716205110) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 15301853284) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 7969822183543728963604) (lf 14430134467) (lf 14430134467)) (lf 8389566565)) (node (node (lf 14161191059) (lf 1135033558861054054) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 1022418280415428628) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980386013) (lf 747685503100567584) (lf 16980386013) (lf 16980386013)) (lf 3195139)) (node (node (lf 14832378011) (lf 9298122882434240004148) (lf 14832378011) (lf 14832378011)) (node (lf 175925887434800) (lf 124807321796646) (lf 175925887434800) (lf 175925887434800)) (node (lf 9076870068535266394310) (lf 891809487940714544) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3350935)) (node (node (lf 127005875364007) (lf 9298167921729048674362) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 7674566187574735667212) (lf 15638143177) (lf 15638143177)) (lf 16980484301) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 8855464088253328293964) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 999881590177972238) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510992432)) (node (node (lf 1207006482650996740) (lf 123154362794062) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11879702673) (lf 9298194964217533874272) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 7305631311597431685142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781943)) (node (node (lf 84023517546404981246148614) (lf 117659421818926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 1022435872735952918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321425) (lf 936853186835775520) (lf 15101321425) (lf 15101321425)) (lf 3326221)) (node (node (lf 157232310435854) (lf 117659958689846) (lf 157232310435854) (lf 157232310435854)) (node (lf 125907840344261) (lf 124809335210040) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 972881985465417784) (lf 132506789388457) (lf 132506789388457)) (lf 3490127))) (node (node (node (lf 1613957) (lf 95666572345390) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 1026943867054456910) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412365) (lf 8560009904213916385294) (lf 53331750412365) (lf 53331750412365)) (lf 8892402629997261095088)) (node (node (lf 1140973581) (lf 15301910628) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 1022424876948422668) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 120959030968342) (lf 15101272217) (lf 15101272217)) (lf 1777849)) (node (node (lf 5972893717) (lf 1035923580263383086) (lf 5972893717) (lf 5972893717)) (node (lf 33539064422427) (lf 124809334964250) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876195) (lf 8560262115688654241824) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 11476983971) (lf 1080963974583681078) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 127558584090728) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133264657432618) (lf 122059749982268) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539291))) (node (node (node (lf 1187975) (lf 837769595309211702) (lf 1187975) (lf 1187975)) (node (lf 129753781928076) (lf 125358956118106) (lf 129753781928076) (lf 129753781928076)) (node (lf 132506252353737) (lf 5903633724897170210836) (lf 132506252353737) (lf 132506252353737)) (lf 2007219)) (node (node (lf 14026940557) (lf 1008923973335646294) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 124807321600014) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 999887088541499418) (lf 122610245001371) (lf 122610245001371)) (lf 16980549853)) (node (node (lf 6107389979) (lf 12080234548) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114740) (lf 1022418281489170468) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8707908163813707907236) (lf 936853187238428710) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 138550948364346) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 124809469689944) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 999917878491414608) (lf 7584194661) (lf 7584194661)) (lf 3359083))) (node (node (node (lf 1812062219) (lf 1008908580172857402) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 16107159664) (lf 131403519221903) (lf 131403519221903)) (node (lf 981902380672499858) (lf 120956211658772) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007269)) (node (node (lf 12013756563) (lf 131950456062064) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1022425976996937748) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269373654) (lf 8560036935707285307424) (lf 123160269373654) (lf 123160269373654)) (lf 3416479)) (node (node (lf 10805747853) (lf 9298140896832749518900) (lf 10805747853) (lf 10805747853)) (node (lf 1441184869865881632) (lf 1022435873809694758) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870067985174806694) (lf 122057602334768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 8486322024707362447494) (lf 9298239979323086733370) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107537483) (lf 990888684440387596) (lf 6107537483) (lf 6107537483)) (lf 8523751535) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 117661435084876) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 999913475881435148) (lf 14698504387) (lf 14698504387)) (lf 7449927727)) (node (node (lf 13624254603) (lf 1135009369739460666) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 8486529212276024311894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 6493947550754970746902) (lf 119311441748119) (lf 119311441748119)) (lf 2023543)) (node (node (lf 1243006692703223812) (lf 102266258800686) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107859607) (lf 1044959918052671508) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062742) (lf 999895885037305888) (lf 14967062742) (lf 14967062742)) (lf 3178761)) (node (node (lf 990879889287708812) (lf 9298194940028278063156) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161584323) (lf 138000520937520) (lf 14161584323) (lf 14161584323)) (node (lf 13282128667113555558440) (lf 990900781484392496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342661))) (node (node (node (lf 1335443) (lf 918829990555516974) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1080976069211586636) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 7674539167076483022862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194321)) (node (node (lf 1679501) (lf 9060728910) (lf 1679501) (lf 1679501)) (node (lf 1466419) (lf 1022395190134030348) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8560009908611962896406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577798361)) (node (node (lf 963853893275631750) (lf 8043744282121173909550) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 1022405086678351898) (lf 3825639449) (lf 3825639449)) (node (lf 123709890961569) (lf 7674728328156437577760) (lf 123709890961569) (lf 123709890961569)) (lf 3227925)) (node (node (lf 6509830169) (lf 138550679928886) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878649892996) (lf 124807857881148) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8855486620552901755048) (lf 1044957171689521208) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178841))) (node (node (node (lf 581639) (lf 98965106835508) (lf 581639) (lf 581639)) (node (lf 11879669925) (lf 125352782102606) (lf 11879669925) (lf 11879669925)) (node (lf 62127843434513) (lf 999895883829346318) (lf 62127843434513) (lf 62127843434513)) (lf 974947)) (node (node (lf 3288473613) (lf 16107044869) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 124809469067276) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558312547386998810) (lf 999913476552523798) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1007707)) (node (node (lf 10805780631) (lf 7896044232040197341236) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 1022418281220735008) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930430971941) (lf 990888686051000356) (lf 59930430971941) (lf 59930430971941)) (lf 3162407)) (node (node (lf 55528894308389) (lf 918836587021303866) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 124809469526084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 972891881472720976) (lf 1941675) (lf 1941675)) (lf 3490145))) (node (node (node (lf 1384581) (lf 981884783385329718) (lf 1384581) (lf 1384581)) (node (lf 11142049619144025096206) (lf 125359358771296) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1080987069898653840) (lf 7969714097152671875092) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2056419)) (node (node (lf 1543675923) (lf 1135026961187028997) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 124809469083662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224362949183415074970) (lf 882809990904578074) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 210015244730478)) (node (node (lf 12550627467) (lf 117659824472116) (lf 12550627467) (lf 12550627467)) (node (lf 12819316910) (lf 1022435873675477028) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798886) (lf 828759092486406192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803)) (node (node (lf 88859811084653856798556166) (lf 8486466146488078221370) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 6789041407241773760524) (lf 14564270279) (lf 14564270279)) (lf 8389501005) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 126457528238156) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921925) (lf 6124994650483552600078) (lf 44535388921925) (lf 44535388921925)) (lf 16175194343)) (node (node (lf 11476885643) (lf 1026932874152804428) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 8486511200076538052698) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 7674539171474529533974) (lf 135804250415255) (lf 135804250415255)) (lf 7986798679)) (node (node (lf 12147925139) (lf 8265060175009817395246) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 1022408384944848918) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556769312) (lf 990893083829141536) (lf 193520556769312) (lf 193520556769312)) (lf 3293449)) (node (node (lf 120957017686156) (lf 102266795671606) (lf 120957017686156) (lf 120957017686156)) (node (lf 8338874188302428700867) (lf 124809335144496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 122060556075056) (lf 15638257893) (lf 15638257893)) (lf 3342663))) (node (node (node (lf 106501) (lf 981880385338818606) (lf 106501) (lf 106501)) (node (lf 3959775267) (lf 15301640270) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 6789122473134578204686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177937)) (node (node (lf 5301985295) (lf 14630821978) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 1022405085738827788) (lf 3959873587) (lf 3959873587)) (node (lf 1549287205854838808) (lf 990888685111476246) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2007257)) (node (node (lf 1253401) (lf 981880384734838830) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 1022418280818081818) (lf 12416639157) (lf 12416639157)) (node (lf 15101272273) (lf 990900780410650656) (lf 15101272273) (lf 15101272273)) (lf 3162391)) (node (node (lf 123156108083344) (lf 9298122883533751631926) (lf 123156108083344) (lf 123156108083344)) (node (lf 47834057990211) (lf 15235530812) (lf 47834057990211) (lf 47834057990211)) (node (lf 909411) (lf 118760007204924) (lf 909411) (lf 909411)) (lf 3293529))) (node (node (node (lf 1630343) (lf 1008905281637974068) (lf 1630343) (lf 1630343)) (node (lf 15906250917) (lf 119861129461846) (lf 15906250917) (lf 15906250917)) (node (lf 101553901283135817486237712) (lf 122055320633358) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 811059)) (node (node (lf 5436219409) (lf 16912523388) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 1022401787338113038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610379350219) (lf 1044957169407819798) (lf 122610379350219) (lf 122610379350219)) (lf 2056379)) (node (node (lf 12416393365) (lf 8855274923874838855732) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998013082) (lf 1022425977802244128) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598382910851810972958756) (lf 936853187104210980) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3309867)) (node (node (lf 11342749859) (lf 102263037739066) (lf 11342749859) (lf 11342749859)) (node (lf 4899528773) (lf 124809469542470) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 14899970238) (lf 1859787) (lf 1859787)) (lf 3408231))) (node (node (node (lf 1384601) (lf 1135007169977434117) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 15033417824) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 792714902304587796) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 10134659219) (lf 123154363039840) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 1022407285298987028) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 122060555894810) (lf 14832853197) (lf 14832853197)) (lf 1974497)) (node (node (lf 981886983751221386) (lf 131953475846196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094107681) (lf 1022413883576811558) (lf 4094107681) (lf 4094107681)) (node (lf 135805324288167) (lf 999900284157624368) (lf 135805324288167) (lf 135805324288167)) (lf 3522875)) (node (node (lf 100617059360931) (lf 9298140900131284402234) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012101) (lf 6789077436038792790028) (lf 15638012101) (lf 15638012101)) (lf 16980484325) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 981896877409255500) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 855766402102116366) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1974385)) (node (node (lf 1206973497100812292) (lf 1089614) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703057) (lf 1026940570264436826) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 6789122477532624715798) (lf 135804653068487) (lf 135804653068487)) (lf 2023639)) (node (node (lf 3691192343) (lf 1080959575597367342) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1022424877619511318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179345) (lf 936836688792485920) (lf 123710025179345) (lf 123710025179345)) (lf 3244301)) (node (node (lf 1812127759) (lf 918834387998048310) (lf 1812127759) (lf 1812127759)) (node (lf 11953940559313576148996) (lf 1022424879901212728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 120958627577912) (lf 15638257833) (lf 15638257833)) (lf 3490125))) (node (node (node (lf 1155205) (lf 1080959577006932014) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 1135024762163740750) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758551566) (lf 7969714093854136991758) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16175145137)) (node (node (lf 95667176464518) (lf 15033171975) (lf 95667176464518) (lf 95667176464518)) (node (lf 12148170899) (lf 1022418279878557708) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 120956345876502) (lf 14564384969) (lf 14564384969)) (lf 16443449529)) (node (node (lf 5972893719) (lf 9298185929530488422446) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 1022425977399590938) (lf 12416622745) (lf 12416622745)) (node (lf 8302034753247350751392) (lf 8560226086891635212320) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326231)) (node (node (lf 11208532131) (lf 9298167919530025418806) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 124809066823768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 120959432949820) (lf 811083) (lf 811083)) (lf 3440987))) (node (node (node (lf 335897) (lf 1135006071070359604) (lf 335897) (lf 335897)) (node (lf 129754184630436) (lf 138552827412566) (lf 129754184630436) (lf 129754184630436)) (node (lf 132506252353741) (lf 999917874062229518) (lf 132506252353741) (lf 132506252353741)) (lf 2056437)) (node (node (lf 14026940559) (lf 1032199) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1022413881966198798) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 855771900465643546) (lf 121510733373595) (lf 121510733373595)) (lf 1711436586065756220)) (node (node (lf 14564139161) (lf 8043699249423435006004) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 124809469231136) (lf 8389107771) (lf 8389107771)) (node (lf 134705543946405) (lf 792724797909237798) (lf 134705543946405) (lf 134705543946405)) (lf 3424565)) (node (node (lf 12148088997) (lf 125356808634426) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 124809469624400) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 999913479773749318) (lf 1663147) (lf 1663147)) (lf 3260777))) (node (node (node (lf 1138699) (lf 918836587491065914) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 138553901154406) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 990893083023835156) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 10403111059) (lf 1135033558995271782) (lf 10403111059) (lf 10403111059)) (node (lf 11437512781245968695318) (lf 124804502355988) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353229) (lf 7231871362397781671968) (lf 16980353229) (lf 16980353229)) (lf 3227907)) (node (node (lf 10403094669) (lf 8265123228703135580212) (lf 10403094669) (lf 10403094669)) (node (lf 175925887434784) (lf 1022424878693253158) (lf 175925887434784) (lf 175925887434784)) (node (lf 9076870068535266394278) (lf 936845484885508144) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375425)) (node (node (lf 6715398561535624495238) (lf 1008908579568877626) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8560262142083443769540) (lf 990879888347234316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2072813) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 810743599498428462) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 9298185946023162839116) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 6493947546356924235790) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510795824)) (node (node (lf 1155211) (lf 125353386082382) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 1035951068054077536) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 7674566193072293806102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577650871)) (node (node (lf 100615582834835) (lf 119858445107246) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 124809334931478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 972881983854805024) (lf 123710025113761) (lf 123710025113761)) (lf 3162383)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 124809469427768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241481) (lf 120959031246904) (lf 15638241481) (lf 15638241481)) (lf 3211601))) (node (node (node (lf 1105927) (lf 819754097288069172) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 1035951066443415630) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434573) (lf 855775198195269646) (lf 62127843434573) (lf 62127843434573)) (lf 974965)) (node (node (lf 2214731791) (lf 15301927012) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 1022425976460066828) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 122058542596118) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 15638143161)) (node (node (lf 3825475609) (lf 100067638165556) (lf 3825475609) (lf 3825475609)) (node (lf 11585104750433446281258) (lf 1044959918455324698) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1892579) (lf 122060555943968) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 12013887651) (lf 918836583800078394) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 1022425980218163268) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 120960775290940) (lf 1958125) (lf 1958125)) (lf 3318163))) (node (node (node (lf 1253511) (lf 918834388602028086) (lf 1253511) (lf 1253511)) (node (lf 129754184581260) (lf 126458467762266) (lf 129754184581260) (lf 129754184581260)) (node (lf 132506252353681) (lf 855766402504769556) (lf 132506252353681) (lf 132506252353681)) (lf 2056439)) (node (node (lf 11879587985) (lf 1080981567373705302) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 1022424877082640398) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410684874907) (lf 8560009910810986151962) (lf 120410684874907) (lf 120410684874907)) (lf 1139548161054703836)) (node (node (lf 50031738707987) (lf 1026919677798498356) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 124805576097828) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074083391570215076) (lf 120959031099430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473719)) (node (node (lf 1368103) (lf 12483280954) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1044959922616074328) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 122060556337232) (lf 8389533805) (lf 8389533805)) (lf 3391851))) (node (node (node (lf 2885902347) (lf 1026922978548154426) (lf 2885902347) (lf 2885902347)) (node (lf 105015105872015) (lf 16912466044) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 936853186030469140) (lf 1761367) (lf 1761367)) (lf 2007221)) (node (node (lf 14161240211) (lf 6862999539014284247086) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1022431474555158548) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373654) (lf 792721499374354464) (lf 123160269373654) (lf 123160269373654)) (lf 3449251)) (node (node (lf 14832378005) (lf 981883683269722164) (lf 14832378005) (lf 14832378005)) (node (lf 4765294659) (lf 124809335062566) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1044931877553012784) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 8486322024707295297670) (lf 1135009369135480890) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 104463000371212) (lf 6107553867) (lf 6107553867)) (lf 7584211023) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p26308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c795809c8fa3183c2bb45598a7a15623ccc7d10ff61e622acc67d0b3215623e6c7ef0f993cee30185648e171fe4385805a9e23016c78881c89e731f2c3fd88069e6f052403a4f3584e607e2799c7a70e5f1ff43974f31897a01d278dc1531e351fce40287f30ca51c36386805a9e5f3cb408387a90e4b1ffc3924f2d87b212ca795c7150e11117e22f80749e530aac15789409e4f0bdc40a875d8ff61d72792c4f9031d3c8e33c87f58ff61fd432947ab8ff21eaa38fc7fd0e3d3c861b282869e3f1a2430184a307521ba475985648f3f1e7c38ac7ff0e293c760aa8f1b81be01d278cc0e100e93c5e051825a9e2b0d6c1ab894c9e27016c0e58f118e7e1c22386c70d020e1f943944e8180b63a043d647a188a21eac3fc87a08e831fe43a04f0f82ae01d2786c29f1e1718441454483826a050c24144cb86863bfc2654f0988e60e2c1e14f07863e0c5c07b8149024d3c1677884e70bb211ec23c823b046e00b2781c0e1035e01c42344f0185820afc75c4eff8ede1df43de4e338d9237ea3d9ce330f650be634982f89dfb037c0d747a58ff61e9277dc7c90f39203e3be876e8fa71fbc3e94765901e1d94371c6c50dc6192c19f4ef99c722002748c61d05220a1a720c6c91d213806364815d1c020d042dd8e409def1b240ae84c69deb20143e14e998a763a62779c0d501693bc62e7866b09cd0be608d82f89ddf0ec42b24eed8b021872775c3ef00e93af63678def06a237dc15f82c11d793ba6740805a9bdf1b3c2eb8243048a37ba3b1c7bf0ec53b9e2fe87048fc31f842de4ee58d861a2c3724ebb8d9e19bc15f82c11d7613a237ec6fd10053b8e21f861e9d4b1b1c1fe85e71d493b8611f85d89dbf3ae42ec47058d8e1f1c3828eb09dbb0dbc6d24ed98bf23b6276dc2391db3029c12d47058f661b84382863f10021b4a76bc8110f653ac636384c7098a16cc75846e78d8a1b9a76ac1a50a213b4e30486e68ef3200c40287788f8f1b0c40788130e0a1bf440087b51da51c0638087c69da7131c26285ab0c861b4a252c0f70259127e2528663093d3b463058e3c9d9f1b143698ecd8ece3b2e36286890c061b8a2b4c53b0ad13b2610d82150ab53b1e29f854303f11f7638287dd0b791eee38087ba8dbf1b3c36f4ec58bce3b0e3628ec10da6388640087050f66203c7104ec187fe1824362863f0c861b8423384c29d7f20143da4ebd88123aee203802c9d731014200802c88cf119c3da4eb781220e3407f802c9d6b17dc12b4e938bf23a4a759ce9d10293ac632486e09d5f15042a1802c9d5b1a2c37047958fde1e52755c803100a1fa2754cdfd0fcd3a9e2fc8e669d4b204c37e87b5101e1c1440086d30c86130a751c5fd0dc13a8629e85f31ccd3a5605382588ecf3a2440746ff8d8a1ba440a86ff0eba204c37e8767045a0abc74a833f1d3f0db417a47518ea23a763fd87d09d3708b413447df8fbe16f274cc3b10ad13a5e06d82a49d2b1ba474382689d27029c12e4e91855e0cfa131c5ad0b76187c13184369d1f052c09246e18d8a1b82746c4c3082a1ecc40887909d171ecc744c81110011d4e3f787529d0f1d4c3f788169d0b07dc30981fa9d0703bc0894e818fca1c3273fc2bd0ce203ec18c4e7d87060f1273dc03b042a06dc0ee42ef86060ce2172c2e50cba0bba73cc04d042e09cc0fb4e7788e6138a73ac0f501e619c2739c2b3069539c6092869f024d39be15883189bd71a746f54e6d8cca19bc24e4e6b8072053c03a45738a7e15cc2ec4e698cfe0ba269bc04f1cd134c673385d90d9a05ba695c217042a095a693cd271a560f5c69b4d259a4a34c41e78d2a9a4b0f541ed8d249cd30e241e14d2787be0f6c6934e678d9e08e42ec4e65860209cc1b04e63809a086403a4e6189ba176272fc2350bf2397620185d8892f125c24886709cb718d42354e59809e0fa403a4e578b1e077272ac2df0cfa0772729c3391ca319fc1764e4f82e20bb2726c17d05d91cfe3ff873e9c9308547244e4b82a606ba724c04d036e07ea000c00d0006000402d83b30e0e1e263fe87889c8f114c03a46db90021b6a722c6c30eca1db4382870110021eec26284c70c8616ac36d4e43815e066a720c651099138fe11c825d02f60d4271ec6c50d1a1ba271dc069097d38e640887649c6f1b14157868d068a384c3714e359c3a1432719c8110f81119e37e881288c3118403684669c6310f41fd84149bdb37b42744bff9b522ffc2088dac9c5f10f42884e2d8d8a182c11686e71c260d0a715c32306ed38a615982ec9c4f14f42ac4e258d3e19c2711c6cd0806139a710c6c50c120ffc370864909851dee33d8df48e071c0c3bd4e1f82ba0d1270ecdfd0f81386e08d81989be719ec6f94e198db216b419f4e178d9e08e41a84e158d8a3852707c6c51c1e1c144008e0b0ece1bf44098e158dca1b9c31f85a90da9382e1a086451c15384e4098e11900a1d9a707c6c50eca203c1a0864b0dc93836155833e9c170d0c2d686d49c131b143d987b50e0a1bf440088130da616a43704e0784720d3a702c2b906d11f7e40287de9c070e0c1f1867d07453806363815d068537fe3bb8dfd9022203a6fdc68d0dc937e638088189bef139c33783509beb13c46f9c5f71be31b2c36f4def89ce37b623c847b005937ae29f861303ea15f26f4c3890795379e1fd83b10869) (q (ReplayFast.packedGroup 6 0x8e47394fcb83a2095a783c4031e0d3f0e34a8fc29f930e1c1cf4fc78bf2029c2164e099c12130c2d585b30da63f163b386e09f87163c7644fbb8f761312764c5750af616fc3098ec91f7607da7e0c7670da93efe4008dfd0dcd3ef630985749f7706dc2ad4fb985560d647da4fb787060f0a7dac6d51df20d027d9c125004202e27d8c21b03ed3ebe0a783389f5b3afc2614fab8cfe0ce27d4c3950eea016a1cec5f1073a389a7c3c5ef1f0d3e9e04480b29f4b03dc7d1c14902493e8601483c49f3f05ac7cec2b31c2d3e6e11183389f331c243a381e49f2f0a2c146823d03f53e5611f834a9f173e2c2634f938ede20127c8c2ab06813e3e04480b89a7b33e42b18d3c9f1b076c1734f8b9d161b527c4c11d0e5e1be27c3c6811c4d3e1611a85d89eff02247794f65811202d27afc43d1bad3cf629e82350be6176279dc5e70da51f9621e87e49e6b035c05b4f1f88de3c6e1fe84c29e0f13ac2704f05834a143a777c2250b4d3a361ff84c29d1300a40924e5781ee049272ac5e71d9d38fe27d847309c1387e06a80b68fbf1f7c3e746f38de61be270cc6c51e3d38360178f3c9c171b3478244cb8d92132a131c60d04c537ee3638e8c9bef087c72b4ded8d9e38fa6f3c6c31c3120460248f7e8fff3d7c78347fd8d9a37b23fdc6c31c151fe63478eee8fef087c72a47ef8d9e37da3f6c6c91c3d1f963028de68f3b14ec3ce47e38d2e3d923f0c6c91c191f6e29d8f3a8fb3013479a47d784463c6a3e5c6c51d110bbe0a482ee8f931b146fd43438d920d0a2a5c5390a95159629d8564839700cc0e541c9806607221cac03507290e5e01a8396813700bc04d4097805e025a04cc02f01310276017809c823b010c08e410980620422058c0410161079e02281e683d301140f441e5808a0792085c0310215073601981cc83d701140f541078062041a1dac04707690ede02383b68767011c1d943b9808e0ee2372c6c50dc9159e29d85668eb320443ac40158fca00523c2c7e50f091d0e3f287428e331f9438c47838fca1f5a37bc7f90ded1df63fc87828e971fe43a547338ff21cca393c7f90e4d1cee3be873a8f2f1f243cb47398f921ce23dfc7ef0fc11ec63f787ec8eaf1fec3ab47878ff61f2a3bac7750f0d1e8e3ba87da8f1f1dd43d847818eea1e8a3aac7750f1d08ce3df82328e9f1efc3ec474d8f7e1d523a3c7bf0e991d163df87448deb1ffc37a47118ffe1e02379c7fd0de51c3e3fe87468ca71fdc32945bd8fc616f2119c74f0465016e388805a8e131c3c02d47078e12016a37cc70700b5005637c80148df71bec00a46f78dee005237ac6f500291dbe3b7877d10361b82402c15d0682194436283430b76192c2da86e10f6b204c40287b509913b4e3628ed2867f1b2419f43458d920d121a0c6c906811b4e36186d28db31b0c36c44c78d8e131a261c6c70985131636384c489931b1c264454d8a7215322a7c5390a9d154629c85509edf013c7b74f6d80923db2747c04b1d1d3bce0248ef28fa314fc3e84edb8bf23b6a784c04f1e11381e3678e069e1b08d47864e71809639c2742c04d1d093b2629e8ec89d0700e47414e7d809e39f275ac2391d69129602584a49f0718247564e778d9a39da739c6cf1ce507de02681f683f301340fc41fb809a07ea0ffc04d03fd0f1e02783c68797013c1e543c5809e0f121e1c04f07850f2602783c89bd3013c6f441fd809a07f2272c6cd09c9138e36684e286a71b3c1a944e98d9a13a2270c6cd09c1139e36684e68383150c0e0438f8a820e3a05cc049017115f629f857c824f012c0934129809604a2096c04b025904ae025812a816f012405b40b3809202ca05ac0490169044e01c8112824b012c092455b8a7a156a2bdc53f0af515e629f85788aef14fc2bb45758a7e15d20eec03b03b90e8601e83a0873f00f41cf43a5807a0e921d1c03d07450e9e01e83a686971b3c1a5434d8d9e0d321a7c6cf069d0d4636783508abb14f42ae455f8a7a157a7b8c0491ee1007601d801c8ab317a42ac4f458bda3d12778c6cd1de13b1e0268ec69c0700f470146f38de600527c0c51b097d3dfe059808b1efb02342ec410580b6041439287089ef70f1c2a0838b0ce13de62e88245048619c47bbc47508ee00b27b9c5d11ee53dd65db8bb315f23cbe09e80351e5d3dce2e780931d5d37e61c6840b004211f23cec6030acd1ba63628609086e1ba46fc879c9ee3035c7b64f6f87120f127b6c08d01693d3629f81f51e993dae027849e9ed30fec21e84369ecf1a243458a8c9ec30ccc7b04de59bca35542a48dd49ecb0ccc090831a9277182c301893a9ec708e40b9825a9e6312ec7984f61866201d200ec061003a07727afc04b009a0c7a7aec53b0c0e1a447af4ef5845a3d72401cef510053d7e0f185669ebb182c3b2c6c30ec91b6e33a85e30d861b6a7adc6750bc61b5636186d49eb314fc7a64f5787622f3a7aac037007609727a9c03900763d4633f8e289bff37fc1bb4f4f845a390236bc6c30dad38361168e0c9e9b164434a87d09e97077c14882689d1311bc26247658daa3a243b24f499e9236d23cdc7ef0f353d262a48da89e8f06941bb4375901a1c0c1ba4ecd8d863b3436a4f418cfe3d027a2c03700760a7c11a82589e870aa419182f49e8300e401d82b1065e0baa79fc20317013cae795805a9e7b) (ReplayFast.packedGroup 6 0x38c23446818d0237c20b2c16902ca00b2359c6850d653cce19c82f11e660472740ce81095545862f98e26a2bf052c2468128a2bb0384231515b8cfe3a0a8acc3830745455e10c81fa9d070514741434b857e090c1a551558afa3ec42ba490b8896111448545f18be20e6c2af51538bf20972818c695206219c28a8c0db01c610aa8a7c6a50d6219c28a6c5eb08b6452e06c842ca29305ac2778ebc8c6718cc31585d89d7719bc75d51478bae090c12287fca28b11bc2645143880613828a0c02703b944fe34c8318a27b1a2c2378e089f833f0437047f98a761fe289dc147024d44e674584c8a26f1b4c7458e8c8b0708342c1513582363292899c149025544c640487b10c353aee27484091d7544be239849ca25b136c75e512b8d3240f2894c5f304b540f6367903ca24f13ec73b4f0789f63c1a892c6e10b6a0cfa891c69b0ae9448615c834aa23f3f241cf8383093944761f783a6a237163c360511987623e0c40b879b0869445e0ae9068a22b0ac433851138afe0a4430e5111836e07da887c403080e0e82886c66505cd442e0ed85f304ad44260aa910781c206ba882c2b7021e0ba2881c25f04b6074411d802ca203198c36050ff8d320cbc73750fd8cee402e1ac86d49fbf11cc7ef46b38be6402a353c6b30d4e19c287dc12921f303ec07c8670a1df43bc37c50f781ce0422218c5bf0b9610aa214c4310b8a10a287ac2b505760ce2879c2bf04860d4286bc3cf06fe041c86b839483cf158c0f350f18be6156a877c70f03ca098405950ed805e032437c50eb818a00bc02180e70e1943a62e385d70859439e16e8112a1cb071c1cb474d8d0a157a39bc7550e6d1616023804319850a66384874d0531160e02280330366160c0f3870f0e7a1be42c281ca8eeb0e543ba871ca1c7038c23550e1884611aa86fc07300de12fa833c06f20cd43760aa81ae9fcb13bc7f250db8b7e172c2164f858bf23e1286cc071035d435e3ba872ca1ab1ddc1bb45838066160c2c08f12a1a701bc0d750d187aa1c2a867c07305491de67158779219b177c33b835b0da9432e1589094a1931a7430981f50aed431e2e285d704ad43162fb831d8d0637c218ac31d0cca0c52861c13d01ce120408e50c18bf210ba85fc0fd0ce142f60dd81dca177148c25f42e38442009c73a82e32173154c0ee50b78212002404b50aba156072285ac67d0ab542ce23f84be8e8b0c2417f86708e371d1438d50b18aaa0e8a857c58f074142b63928106a1571d1439550a98a5e11a2853c0790161429604080d101691b8e6fe8e390dc5428e33686610635428636486470f7e1dac40b86e28c8f191c327909f8dc24276709833ea13708e470b82b3057e096c12e9099843a077284bc2a906460b3a84ac699062d424e06f8e4a9dd700f4775509189e63f1a847c4730941279e4f3835715194236325833ea11708140f5508987ba2f62843cbcd16fa158c5ef5085860604aa841c7090e9e162a840cf77094141fe3448ecb1d661f6a83ec6650cde128283dc081016541e60d981c8a0ef0b345b28b6716822d8c2858f2ea0eb19dc4bc50558cea3b3a552c1a506f5256682a84ed14d641542788aa509de13447ce8959144a292c304905d887a40860d290118dce387670e851092b34044810905b134a1a343e4901d1026256437e835b0dad408648b88130dfa4082552d05509de13c45528a27034a41743808511149b10f452650738d9e0ae4712435385720d4a48bd0351da6245a838c0d3016d415682a8a60a0df0a4404a825a846708cc37d4c31832e30c2836c75705a141ae11f8e72a0bb412453e5055a0ba13d482a506985560d541a0506780d20a921a9c35f047e0d4a832c38b08f9418e1fe8416a0bf3ba482f4f339e6612ba830c11b0d26413a82fc7ad095d417628986f0a0b70ae41af8f949ff705747fd50598bce1b6282bc0f7024d41562608502a0a7056470b50518c9216cc261504f86460aa417b504d865e40ca825c2b91fc1412640c880b0dce1b942d490478c7e1b4a822c15d207d410e08d82f6a083069470d4ffb86ae3fea81fc3570ff540f615c8670a0731ef43dd880f103240e281dc5bb068940e637386e50b6a192c1a2503786b21f8281ac60b0dcd40ce1588e68a0631ab42ba502f857607e2816c68503b640ae158832f05cd40a611a825aa04f08d41455025818a0272811c1db05d940161598fd9200925662f389590566176c2f385e3143a076c6f64e2b86b638aa810cf3b0dae0d6c4ac501f87fe183421c4f8d8d0a3e3280ec6d30ece1b9280dc0af08713de67bc8350a0331a6c33850178cfa3f0a2dbc5b709854056040802ca0271a542be50118cee25ba807c6091c7940360a28124a017076c2ad50099d663d72803c69b0aed4016159834c8f8f1f1c37250038cee1b5a800c0af0c1a09aa17cc2af05f13da6057860d1ed13ffe2eb825a9ffb0abc1a04ffb9c8a0d027fcc14b025507f610c81fc9fef3a2c2634ff580d211aa7f9c2b305d13fc62f386d3100237f47694cc99992065462b4fef8a6a14bc69d4fed828e04927f5c1db1fd317cc2af4fe782d63af27f2c4031f8d3f8e0b58fde9fc308e41a54fdf880613bc2734fdd856619c27edc8030a1d3f661a8823f06d13f5e3dd88190dc93f5640986fd0da53f4e2f186750da53f462fa84f71be13f3e04580b89f9b))) (q (q (ReplayFast.packedGroup 6 0x1b403583a3172700ac0ee4493892603ec0934b8d81ee3a3a5c1c06d1c752dce1f18fb696df00d41ec8ee896d722745d14b5d9a561f6418c81fa95df2bbc5c2837317252c16560850b15852bbe1b78371170522761b78b948e57022475741cd9676142c59c411f8ba2478a085c32f2325007608585f70cb21bac37685d11eaa37c429e854109ee13c41d2801d023e09748e181cd05ba1caa3b1c04b009a428a395c503173e0dbc5d741cd833e19b429f8659030a0ba482686bb0d7a0cdc7248e57039a1d8c75781670e551d8e0b1872b86ca475457c8bbd15762ecc5ba8b1507b643aa0e6c6610cd6018c027805d08d6128c27e8bdd1139047e29e8541074a00742e88f550cd619b432c817b0146027c0c1824d05da2bbc08f884d1d5e039408081cd04461af417781a51ee907363b181390a7a15041d2804b1d5e039408487290e861cac5b681cd06de2dcc83c8b5e839b07345ae472b8cb219b4176853d0a7e3bbc35c83f312d646e41b78b990a162e6a08fc66d0a7a15041d285d11eaa19ac29f8543009a34ac0fd87d91d5e0bc40728101060e047c09180750a021d8c39586b907e62f747ba4763a36e2bda395c13902121ca439587430ec62c145af836f16b92c160e6820b065107365d09179041a0732577c24d0ba23d54335866d0a7e150c57882230d762bbc02681fb060e46ca578d1bd16ba2e4c1668af495df2e3412691bd234e17447aa8b6d160a2c1c57d8af115ea2bbc2a480450366088c35e81cb054a475439e873f04c21c3c38381e7019a2bf48b98afe960b196433682ed0cc219ac58291bb00c601c403983f11d5e1b040808339024614045b582cd175d2c168de819f1e260b345948b5d01d21af483b401d8ba23d54330866b0cda14f42a1865904b6095c0bd809f030647448d38b6f232646240ee801d0d8246745c6807300de3abc8dd84bf01ca04042458b05214a467c8cd8b9f05922eba8cdc13902121ca48cd8ee9234702fc5714b6f8cda196416282e906421aec35e91cf233a47545c691d316de2e2459a8b77019603a402291a2971b0f348dd8f3e96df47548d391d316de2cac5968045019646aa5b7c0e906e22dbc5c68045232e06a48d1410b8bee19646f885d10216060412d810b01be17dc32c8df10dda4794336817f23b547962e8818123c709748e1825aa3c318645a851dd95da04f45a9410b8bee196437586ed0ba23d546f8853d0a7e150c2a084f7074a2d3401a91e10e2e1c5408581790306097412d8aaf043a470c16e810f168e2d2c3ec8b43008a081c8ee86b916b20f6c8f18707026a2c2c02591a51ee5478e05d80bd054a09e456851dd968e00d4330853d0a7e19645a986c107b2050c777870b07e603245a8410ba3c21c5c39385d10cda196457691dd02f6097412d91c3058a0ba435e8b53027a042a8f0c53d0a820e945a691e523ba05ec8f151dd95da14f42a083a5169a2d243368659164e0614074809f23c22d0417682cd23ce2d1c35d91dd16b1479e5a482cd0ba214fc2a1813b04160424394872b0e861d8c8eb832916860bc469581faa3c32d2412691d1168a2d0c022820523c2464c1b68b46a3c32bb459380e90a7a15041d28b4d0cda196416282e90d761af45ac8b5307b604f48d180cf23c147960c191e3955e477c8f0c46116a1477e20880c9013947762a4896ca3b7392c17451d9859204ec0844b7386de2dca8dbc36f15e946ce0808eae9e7f46cc5e483d717b12db68db8f3f16d9475e16690789e27469c5d88b5f15ee2e945b98ba9236e46cc09c8549008a06cc0668f12a3ab050409c8b00a3a70dc457951d18ba23d54335866d0a7a14fc2a18659009a34ac0fd8e7b1d5e0ba41838100a39f469c29f854317622e145c98b3115ee2e9410880cb043e464c09c80e907b60b1408487291dd201140218b731626473618381faa3971ca408351c981a241ea8e3c0c5238b01ec04b51c38a7a150c84c51c1819e030457151bf85e624fa8ded1bd15ee0b1c57751bd85920b2c5af51bb8a5243828dccba90a162eaa8dbc20d04122d6a8dac03500662d8a8d9c3df07b62f028d8c1b31e2146be2088e0ca35746ac38351ad818a033456050b78e4a42da8d5c725021546a621283a4a34f00c401a8afaa34b035413c82a4a337033409c80310e523ba41ef919aa34700c408251a185ba464a8c7cbd90a162f7a8b9c04f0ba214fc2a0852907ca0f1c870825d04b600ec10f80e322e6463c03a519f808a010456a51858c3246128ced19d172208145c0519d842208245b7519b97220dc45d8519996ae2f765eb850b17b9465e0748f2ea32b0f4438351938a7a150c8b847858a922d3239ac7850e69464602380431631463e0a4918d8cc219ac29f8541078a128a8c5cb5517aa142c5ed51898a7a150c11081dca30f14f42a083a28e9f1d3c384518584ca0a628c1c715012d107e20f83eb074145a601c9168a3030fac1d1517f87d60374210846aa2fb204c7088340a2f714f429f806300c2169a8bccb5d0a922e5a8bbc1fb050d438606e90e0a2e7055c03a822322e545d673d8286a2e7087c12c4f5781ba118a44ec6610cd614fc025804f11d6129c46e8f57113945c610f81dca1d70824875516f8cf21524167516d979e2f742408b20a2d7089c19c516981e2020c75751678a7a14fc038806f0b4d45961f9863922c7) (ReplayFast.packedGroup 6 0x31bc00d8397062604e409e8cff0d6a35e2189c31301ca31bc083872d0f1e0e5c0148b6f1ae60fbc2b784b3095a0f4c1ee847f1aea35dc8f58421215d15be5b78d7307de0e5c3bf8c6f03c2039401485090ade45cc6bb842122fe16641d0456f8ade0e5a5b7cc6f01ca041c396878f0e520e5c3bf81e116de3cb42b7cd7b0352060467f43978d5a31bc6fb8bfb072e02ec05e8c430adb008405a439797f60394637877f03c200a438683cd072e10342b683d923c915b66378bfb072e10343bf80e503c21c341e680291af247941e7856f1ae90e5e3bf80e5020e1ca438c8b85170e0264006807b19c203dc07f80fd195a19c41cb86a71af10e5e07281e10e1a0f34083803100520e5c6ba856d07891dfe021877f19591ad61fa86b4872f0f4c1cb425584aa171c12f50e5886647b285ccbfb1f8706046bd4df7827a04ec6bc86bf1acd1dfe0138029008e01143bf8d751aae048c1f48571078d1fde023870c8497092c2ec477f808e01146ba91e91aad1cde386804123d91cd66bc8711891a0f0a354c15501c246aa2b7c3e9092f00a48cf8d7c872f120402181e100421c8c39487891dd20ecc05d80ab23d90c4e35c8d7885c7047439b83b683c307846b382131afe082c6a282071aae08040138b85170e0c4c171856f03f60c3c6b8431383c2359c1098d7f041635141038d570402009c0148b85170e31bc8588d730d52077485c85450e2207ec0fc82bd072e1a9c0f08d67040e355c1898cad170a2e1c33180ff1cfe338413f8fa0872f08040f08d67040e355c01381fb057a0bc41098d7f062632b402c80210036005c0148b85170e35e41cb8d7523d63ddc34f849709410e5e1bf90c30e6a0e5a388c1e11ace082c6a282131afe009c10086a90b1e077235ac1551ee91aa60f08553856e39a2170c4af215a1ea20f0c313195a1fdc6ba81e1058a1aa41708c6f0d6a1afc6bc42e18d52078415b85530402009c5c28b8701ea0b848db86711aae15bc0fd46b58902016402b90f70e5a1e3c25746a99afe009c2a987f71bee08041048d570d2a07ea0f0c7f70aa6080401386b503c235fc10682091a8a355c0ee8fc303f5078635a87f71aea154c1898cad00b208040138029170a2e1c35f8d7909021c442a290e503f6355c1018d45216235cc1bf86a918de0e5c3bf87890e5e0edc0f090c28d531aa473a50e58aa63f0a388c313195a08040138029170a2e1c0ee8d450406355c0fd85610ade39d463791f506fe016424083b70f161c9438890e48d6b1fdc2a980270caa1ad46fbc2011afe08246ab81fb1d0a15d23fbc201004e37dc6bf820d1a8a1fdc33e867f03b91fde1008553004e37dc6bf82091aae07ec34a81f7041a35143fb8b85170e39d48fc81dd1a5617cc11a83e323c6096c05291aaa3f331bc1008553004e37dc6bf82091aae07ec34a820d1a8a1fdc5c28b87058a0b5c23b91f90d7a35e28fcc313195a016402b80e523f201b41f183e51ae635dc87b872d0f1e12cc28591efa3de33fa8fcc02907853e860cb8c429bef154c1898cad00b2015c1008017004e2e145c386a907d21ad435f91e91cea35e46ab8c6f040635147d08df7058a43dc396878f23f212ba3fbc6bb0fed47a62b881fa8fef0cdc2a98201002e009c5c38d7f041a08246a28d570fee077469581fb03ee17cc11a91e923c547e601491f788fe0f0a8f4c25b083a15ca2a9c5531a8a080c8f450e580b2015c87290f6a3eb35cc8f9c3ef0745154e34c8552a3d70fa41e345538aa647aa8f8c18304b547ae6bf820923d3355c1808d709a5745840ee4553865e2e145c382bd062632b4100802703ba154c338847701fe338469581531e67064467f4d2b862632b402c805704020394014858f0d7e167c6bc83c71aea1204799431384022e145c38d2b0626359c18383091aae08241018d7f23d23512189cd2b23e22e145c382070416084c6ab8d451afe0c4c8f94d2b840234ac6b3814923d60ce2695c20b1a8a084c6bf8b85170e080401382071aae07ec2b790f90cfe34aa8f9cd2b21f11ade35b90f8a3e303bc8f580f91cd147be0d785091e5d47ae8f88d7f23d608045c28b8723de0c1c34e8d5723d2080c6a251efa3d603ec5c28b8723e6355c10191ef1a8947ce0a491f11afe47ac07780f904022e145c3856f23d2394a8f8d1eb01f62e145c3820d042635146b391ef8d2a0b5a8f5c201004e47ac6bf82090426355c8e68d66a3d72e145c391eb0cfe43e28f6c0b5188547ae07780f90caa1aa417451e981f6009c87c82d72171479e0ca8193195a03dc67051e5873e35ca8f1c38307c60e7a8edc3ed097d41de0649076a3a714840d751d180f602628e7c219067146f687c8126a37703bc0934305860a0bec3384e59844239628dbc2070406359c16e8d44a1a3011c86851ab802e006c03a42df83760b0a16bc2df05ae19c285bc715216d42ce02181310df21cbc859811ca2bb0fc48ae519f89120f0a8cdc6970d2a0f1a72dc3f30a52396a16cc2d703b9021e08982d905c219c2042c085010e1762858c3ef21611c36018870ca2e700c409e83dd0e1943ae03c9077882202627dbc14b20ad3dd601b80d900e93c4e1aa87e08e370e1c1d2427184e209f42ec409b81361c6c83c4e3b81d20b2c0844d2b8aa639ea384c04507aa158c3848baf8e8e07a25cfc02b004e0e8c0388112972b)) (q (ReplayFast.packedGroup 6 0x179c5058edb14de0a4414f8a2d12423b4c40b87532001097e12f896b0dc629ba45ac29f2051097e2ed88b514da43145c2825f14160ac42f289a114ce29bc35981db1c6615fc2c68637102e29a412b87d3046a3d74490425f916a29b42ed868309ee282c2f28a670d66076c31b825f03060bb245ac8b9116a178c2f38a670be2282a371c2ab06aa1b8a7e1c80f101a1b5a7d0ce39067d17c634281db1d2617c411d8237005a0adc08782ec9f0313c42f74f75880613bc27246e39e1e1a3434489a114d23d3449086e31e671bac5364f19a3c615d2787c5a90b5a427a371c60b045a0d5c371864b1c370cfc388c80f0e211b8e1ab860b045a1b8c4008f5b14ce1b844098e111e260cfc4b586450daa177c5358df78b321aca6ecc2231e1d35fe1808e789af31a6c2bd4d75808604dc38541cb841215240d981ca850709041418f7c83e7013401681f3024935ce06b8f648efb12d424f43958bda18f2003c0350efa1c2c00383949acf03547d34d578b7e173412b4d458d2e129a67fc0d701653386048808f0bb132b615a802c98df03740c74c5782da00b2621c5e707fa104a5fdc1471e312e1e3678fdc970b13dc18e4b6f9c2e399c408c16702c63aba3fbc2710fbb0354408478b87f6104a3bfc2930c390a361f283c4850b0a342e6828484d7180413547378a7617ec3ee47358b1e43222f7c5ef0d011c4640d86e68deb204c7088ffc8d6f074c0e046ab9d5e380c1c18671057e00b2353c8090f9a15422b7c0d31ec9125e249905709cd10863e48e1b07731ce440c43978476024a189c22d1c6d078662b8ddd0866376207dc499024d01f60a483030249005e5c28b87062632b400b856f1af1005e00b83d301f635d200bc397062632b40778c6f002e01bc03581e101ca01f46ba80470e1a1adc67f81af062632b403e8d751afa0e5c02380ef18de03940f0870d0d6e148467f407d8052005c03991f700f90ece38a91d080fb0c4c65683b31af203bc637807d1aea03ec1cb86aa876701f424b422780521c4207dc313195a005c039802901f635fc1f0873481f70c4c656839701de31bc00b81e101ca086c11082271aae35146b382cb02121ca43a1907880fb0c4c65680f901f62e145c3807d07a60f546bc86a71afd01f66be8313195a03bc637803103c2011c1cb801700fa355c10a8d450432359c07b8ce11c761ca4774806b00421adc67f83b321ca0ee46bb43b3862632b40778c6f0e461e2400b807d1aae08646b382151a8a0b2c1d98013084101f600b806b004247b400b806b004201f48728d771afa0ee48f38cfe8773005c037806b0e5901f61898cad072e03bc63780e500fa004c1d990ad0f1501f61898cad01de31bc00b807d0772158c6bf8221044e35146b382cb08430e5c1898cad01de31bc0f080e52156042203ec313195a03dc670807d008e0e5c0778c6f0062005c03981e101ca00a43c587890dea1be41bf80c3017a35cc6bb842117f50e5e1898cad01de31bc5c28b87027a04ec6bc83971acd1ad607f90be895b01e425646a980de01ac0d744ad817a0262189c31319fe005c03586a88627005c035802116dd041e0d981e4802f005c07880ef19c232b40838f3283d70f9c03a4107802e053408391ab01e233840778cad01a63e82083c01701de32b403680f119c200840cb91ec802f0784072801b002e31bc1898d7f095a07ac6bc83e10d6a1dfc39b8147020e35dc070807507ca1fdc6ba41078d6a1cdc0a3877f062635fc0f58d7907c212b463781e101ca006c00b870d020e011c02080030e5235d4621871901a601d41f18d7320ee42e239bc77f0d6a0c4c6bf81eb1af212b463780e519fe1cdc6bb850b1bee3cbc6b94df787c20784072870d008e35d46be849916e52dbe8f391ec8e6f1ad407b818518de1dfc1898d7f03d635e41f084ad03c2039401080dd0e6d1dfe05d86b50036005c3bf8075028e33fc35bc0bf018a1ada3bfc0bb00e21dfc6bb80cd19fe474c6be477f80e202ec0f58d7918de039401083eb1ae602d462180bf23dd1cb628f81ae8d6b0c4c6bf81eb1af20f842568c6f03c203940148cad00861c3435a847f090235d41e183e51aee032406186b797f6429462146b587c20b82355c0e505c11086210839e8d5300846bd91ed032e05d467044b3881a02620f5c1eb092f35d41f3849683d712cc67f81eb1aee00848f38c430623035c05a41eb895a0c4c6bf8c6f006207842598cff019a0f540238311195a1be4387819123ce33846218d7102c60d941b382f104c209fc6ab856303d50c465c28b87029635c46be848b02560c4435790f88adf1abc35190f8896712b41898d7f18de078400d801702aa12cc6bb83df0ade32b402186a91aea35f428d86ab1eea01d45fd80bb01a643b4621871f0866429c0cb826119c235c405d8155006203940b190b305e20d82355c3ed1ae61aac06490b88d5700c40f090d10e2e35ec0c0817517f6338403d90768d5335f41f3815509123e022b7c1550036005c2b78d7507ce123403a81ad097d15be07b8ce1062635fc2598d7702aa12b4637803103c2006c00b80290ade35cc1f68f7500ea2fec05d807b21a21c5c04c840d073d15be02380f719c20f7c01881e11f862fec03d80c91e5641da256cc6f026204f409d8cad1af212b46b344b387e21aa2256cb85170e0e5e35586b68627) (ReplayFast.packedGroup 6 0x450a964c5ed04b10c5e0f78316a3d319bc922840709d113868f391e909c14b1e0b4840909d14b160f79208a587182437052c18bda096a2b4c6030ad1430627790c09f870d647e152bf8bba1efa95ec3a507ed4aee06980b4a5730ae495bc16b1c2d491615d9244a56b429414452b38bae101c2048f550059157e27890c483ab157c0ea50a18c120fec85046838d064452958c80b1e753c66307858d1e32389a957c15d20721312892d2af12960d6c4fa45b78fea3afc2db45b98d8a16e23e5cf0f22fd1da67eb87ca8ca7119c74646478ed2191a2dcc5b90ca61fd44078647902a44922dcc5b90c8d3f0e7e187e0a55f0d5c1aa89809dc3184477052ad87de461a8b9c61122e5433e03690ce9bdf05ac6f752ab98a232f40ca8d20a55318ec21552a7853e4a9611a8ed8a2ab0acc11c8b6f1d26074434047598eb21dda1e0c3c122a94a8e35a8ce102dd4a8611a8e92865b0ac4088832d05d148561499214a53f0fb41d3522f8526180430f455f807a00ec2af41d583aa48ba94ec36f1a414a6e051818ea533070c169529788ae4a1a94ac2b11f194a4e11a902724124294948c1b704b14a3e201842ca51b053c089528b82d608fc936528982d6062a943c40321214a16091847702014a0e3088368a5030da47f0527f84c20da2919c42d246610ba327ce390c9d49f62e78670a4f70f8474052798dc619c293bc51d2121193e2dc864f067d49d630c8dd2a4e712d434b908ea4df15fc93752718d3219fc19786c0a4df0c8436051018cb64402936c2b306a1410e3499042a4d70da4739526987b23a02933c6950ae9499632e86650d81498e1b48fcca4c30fec3df474b8e9607a2306c60d0f7d497e19182d0a4bb0134027857ca4b701cc0fc479f8f3e113292cc1b703f115762f9855ca4af13b40b59126a4ab0dcc69052538a3a114c8f383a28df71d1c37d51fb857647ea77fceff20d1494620484070dc600b40e882e6a05719fc815524f8d4a021a874c0a721d23b62926c60f0729492e2398670a49313ec8974e019dae38e4700524783220dda922c2bd00590d0e26485bb068548fe2ff923ea4870e8c21452418d3a07d418d4b858bea2e1291fc43f0c351d4613487510acd436e27980a722a6436a91ec57f0d65391e15a8e46a47703c40895239823632ca8a9c1ab0222487286dc5f90b9a436c8a98f5503ae1162723c2371c8d486e2e285d704b9107611a921b0bf208d429e8f8503b6107290dc53d0be63e1490d9230a46f42940c54fad9f5a05ba91ac03b006e0952917c74d245e156a919c453074548c67c286b3245f0fbc1cf4a1f8bc2177450f522d805205ba811c685204548ae1b88d209cbb17ac72e4e059c0e381470b522986e235b2913c17704b948960e8825ca44705dc16e8254a44303dc03e4385870a102a90fc36f189f32e40ca8c4e9897312c659521d89e6029c0c74ee38bfe3b8a6c9d1471d760d426b4cd7b1ada0dbc6824d099b2635a41b88d08a4370e142ec52198b7e172c2135217870a0e9290ac6010c39484e2c792118d2a15da0eac1d500593f667ec834ca41f054408943c1809e0f04016520d8296049a744c0711d11482e1c6847ca4130a1c779828ea40f39b474784a6a40b07bc144520383de0a12900c429085a00f475c4fad804a11f27a5cead08de3eb4409475f845a0abc0f182f504d21d4c3af47d18c1e18f47a587d0a21b19548864fcb846e3f2a8ffc2b103a247ea8fecf8f0172022c1a84e418d1a37f471c86e10b6a39028fdc23d03de070269bd0c91bd60fa47848d3709cd47e67ad88011c7237f433a85e31f6a0d0c32591f78b6a1b828fac5e30cea15328f7c40309c947b627691ea8eff18043bf51eba3ce059427184e508f647a6204802ca3cf11e420384e0a183100c05390c09d4f100c7534ff787fa3fdc7e94e4783a2070222cc4591c8d4796203840902ca00b40878188a3af475c33784e0a3af1394270865b08f20b9c0e88164a37717b48dbc23904ad467e1ab822d1eb63be47204e918c2643240fa857f1d2145fe1ab86d5100238e43468e410b6a3f027d0c8010b6a3e828b9c2350bda1762265c15d0dce1b942da85b30c92132a8aecdeb219245661f483c29ddb0a4c776512d8daa1d9e3b387c8a23313b47f34f0788e63c1a888c16b21330ae41a84f8b8bf2454c84c825a88bf0ff47c5445d88ba117a81bd0fd1df240da876c2b91c2d3de63678f789c3314ec70c4cad8ba632b2534c5df14d10b8609e82e08137080c04d470984121c22043c14f010d40c629f90309ef7013c7bd4dfb87fa37ea37fc60b0dfd1dbe346876e8eff177c3bf50eb8c124462873c4cd2259191e2d78646a1cb17f471e4bfb80962fea71dc13b1c75432e0638098a17f030c87550b98406475a859c13721ed079e10481e69fdf14747f742d9843e0b62857c145237542b6298915ca0f3080c83c411f8b82047a855c14f21cd429e19790ca8ff318143fc5085817a429a82bc14921091e76344879c8fb71a243ed47d9842e1f627fec21522213fae1f191589fbb0fb48c34f858d0a3faa73ec3e51edd38ce1f18e7c8edf1dbc7204cad8d6a02440b74c4b832a312a534cfd51c791b8e15b8cac8d033ae4780816306a1097e2ed825f14d617742f085df14ce282c3408a6c883b3e1420e82588d0313dc340425f84be27542d686eb14da)))) (q (q (ReplayFast.packedGroup 6 0x4db2566d39b0322064c566539f8a7e150c10b81faa73b055477e458b852e162a9cdcb0b032e2b429ccc0390a86150404480f100594d6629f8543043607ea58ccb0f164a158c58c530da61a18f29a0c66d268219649ac539786ca0a3a9cac6910c0e1d7a9c9c07100e60ce29c7d38f17954e369c68b4ea11342241f083df17a542268448bdea7231744749441f8a7a150420f538f97b2158c5bd538d9686158c5ac538b881a0e929c4c071230d1a9e2f186750d4e3f4a9c3c3db07c22f0a9c2c53f0a86455a9c1c53f0a820f129c0c3c5177d4dfe19c822304ad4df62e885c104b94dee0a491ab00f94de61b88ba4a6ef0d544ff537586b60d5c4a953738b92170435d863ca6e32ae45d2841117512cfe5928191167d4dbe2e885c104b12c265848acf032a2c9a0fcc21b03f14db604f825ca21314c4884536b8cc2196431a86c0891b14fc2a0848d078d2d6e5ad854916ed4da62e085d104ad46e61f5918686eb0dd47ad47858f0a2d025a4d1b916913bc62a185411de124f630085fb12794d9e00e86f0a6cb14f429f806d00d6169a778c1651de14d8e36084b50de14d8633085d10cda170429f854326c12bbe5778b49168e0db45a251e196b247845a24b6f8b92173c33685c116dd4d865ae90a2a6bf2da42a48bc4a6bb173c29e85c10a820fac9adc42d07493cae5a68abd166a031409c8f2aa6b3441404f8eae8e5703dc3954eb387e211a22b4cecb1d6615a2836d06d0da94d5e1ab86d89c4b491471253558b46169403a53519bbe31642198dda9a8b013c02584731a89143621e93510a194d4e76589d8a6a33afc37e8f1b0c863cea9a7c3fb21d54bb687589d8a40f1a5492e515f886634ca806c59124cd396601d8e58844f0f9c113915e9e871a347a144a78096013c2534e9f8cca481a0f4c2f303d13a6e077900c83d7013c0f54e2b9d3e3a6a136c1a51c55099e13685b504cd1d963058764a3ef064c629503b88de4bb481d8345102647da9a6cecb1d661e729a5c3e5078d4b66155867725b13a663478e98a4f319fc36685cf081249e293ec6cd24fa13a20eac47908f617140ea52bf8a724afa8bfc0d50549193e36486d510122004327932e9cb7037472d509d8cea45fa3b2c7652696191484e534b8dc218fc3b253498bbe1b529a3c5e50cea1b528acc57d0aee0e248ac5345989a34540ca8cb49d633b5c6fe8eb09d33181474c534387fe131a96ac08300593f5e7eb84c6a0ab178c82a524b8d9a492a7d0cf0f25aa3e8436a53418cfe00ec01c82ea83ab102420181d4a67f01148d84ffb82ba3fea74ac5f91d2922d62f688b4a48349041b3533d901e0cfa99dc5d7084d4ce62768e3ea5d34ba4509533782b24012482c6090c16241299ac15d03354cce71c8dfd21194cc634586e4a11b1b9c37285b521194cbe116860c9ff713143288ffa9e9301b486c4d4b9e92352a3fcc5810ff14cb63808ed49d573aac79d461b8b02186a995c68d0f953bd61ab8ef4a653184472e531986ae132a86dc5f921b64552943c047008a15a2275c4eb1c451d3e1ff93188b131d3c2c4525389d64a1c86085f124a54c9e0d28e2ea64b0a4c77153238d2e1b02990c43b1fc94c7e75290490dca1eec98ec6491e353c5e2f68f169d573aac917531b811205ba98cc6091e954c5e2fe8f4aa62b17f437351b1840646c2989c12b024a1a5c87c4dd987da00f402480d51bb14c4609e80e902091f7e3ef8f5c9bdf4c042788deea61f044c0c252b18f764ac2746c46f1d194c362bf930ba3ea3ce47e94c4387b20f746214f2b9e56471a984c7b10ed51c36073870ca21708d414f910a8f7f0ff43df4ee18d9e3b82341c6cb0d0539763668e5ca0331b3480c45698d1215a2939c4fb24e5287e2ef8a1e85b306ec16c530189e205ac1a8865d26021fba877c04521dd1aae02786aaa60f0ff420a529382721c327b4c79b1ed11076308829f08390eae14f9292815b0fec21f85ff086e10d405580ad07551f0e03887c2a60b01a42315303887a1e2a980c5c51be11f0e03484648a1b1f0c2864ef99df23d3a30dc5fb0c354bfe0538254a5fb08b419f4ee38bc23b8a97dc29f06c54be614f8394a5ef0e0c1d0503b9c223afc81d52f58896178430f52f38bfa186a72fc6cd0a7e184c72f4a25888a2892889c6b32226442a81dd03b099149862f39260a5e314e42f28a82a5df172c2174a838d92182c11687be940711142258a028ca7194c961480582362a0a265c8051c26132a1d5c3ab0de50a1e11a8611053e0a1a976c80f10361db43dd846f0dc216cc26452eb8c220a22974c43f14654b9e0678706a5c7182c97147cb855e1f2a972c2350511091e123824f0bb14b8e3048918a5c30b740c745938c1e15e22bac5930d36183c1df85748627182c18952df814210142165129847244a296ec1450251407e0578c528d0b02bc80f41d58d0a075296acf0f1f81406629f9018a247184c891458d8c1e1a6c2c685748037006c96a52db81f204b296cc33f1df21b5296bc5df0da54b5602f81129cd7088c735416d858205b41a6506da0da201a764ce2723c63b2280cc47320314b4e87c812ca5a342946b9842c94d317f453452cf846a442a233c4671d5916de36386e1102a16dc40952cd85560b4a84fc60b045a427a3fac47320e51ede3fa87b7098518361ff860ca597173412d514389de) (q (ReplayFast.packedGroup 6 0x2e240208b97027600c429e8e7b23122ddc8c28bc8800b0f9c394804b01062e5c09d800516c600ec3958b3501d20804084400587ce1ca40f38bc1001612340418b97027600c41658109000a003c788400b81062e5c05d80cf018603240668b8915be2af45a6800b01022ddc13a80b287cf079c5e0874307ce033c061851b17122b7c5bb86bf842e15b613a8ec687cf079c5e0848d01062e5c09d80310cc219647748047177e15b41f383e90d8115b601881e7178212340418b9702763ba40239383177d12361e683dd07a212345e141e781062e5c2b68b4d2746079c59a80e901062e5c09d832902121ca43a181030ec22d8c29f854317661f6483c8b768adb020c5cb80e10ada002c5bb939f26c2051c845456d9712020c9d58b968653020c5cb820185922e920f3c083020619b432c81e704020bac08f420183ce020c08185d10b821d8412d41e783ce05cc5a641e781064ebc5cb41578a7a14fc1008213041e2f245c4863907e6169a041c08302ae2d349bc8b8882af020c5c4832903ce055c38a8173157a031c04b80791ae62b7a041c32902ae1c942b68abd006e020c1268b63174a0b340b98b4d0272042407280e71d5e012c58b456d8ada1afc0f381570e422d3409c90b68e43054c9d3456d83ce038c19480bd1eca2b7a1d6c2791f4d0ca635f83ad169a055c38a8b3506522af43908b8902a603a40f38725021204f42b68bc28e43031c8e246bf858a464c5b182cd174915b62988efc875b2cd41948abd02ae1c548e34329966a0ca41d68ba501d2055c3928109058a0b348c98b62875b054c0f380dd006e055c39f813d02622f0c58b83f11cc62fec5bb821f07590ca65a68b35214a1cc20f3c1570e7e00c40f38b77008a146c35f8b89040a1c845a68139065209841328adf23921d2439081e716ee1afc5c48205008a15b40188f2a8e931afc5c481e716ee00c402281570e7e146c1028721169a04e4194826515be09847c7432997820ca42b682988e63064c56f472182ae1cfc0f38b770a361c543908abd03022f12390d1c5166a05d45e246bf82ae1cfc0f38b770a361c543908adf0d7e2af403c80968d7f093435f472183ce2ddc0ab873f0a360eb402481570e2a00ec8c9824d058a2af485b91c502622cd43958b168d7f055c39f81e7075a2dda28dcbc1019e03245c48abd049a0eb65d290b916c5055e0ab81e7a70a0c045d9415782ae0eb455e401383ce158c00983b6875b00dc5bb83ad162e04c43988031008a146c38381030cd619b45d990a91712032c0608b4d15be012404081732365146e29f8541079a146c35f8bc907aa4e0228dc3cd0cc219b4333853f0cb21d245e1415796ee0eb458b81310e62011401886610cda199c29f86590e42146c038815702a62f0c5a680c50e0e1d261e9918d27411c8605d87070ada035c07091b48adb469c5e0451b96ee0eb458b81310e620114018856d1712146c5e3456d875a2c5c8548bb2875b0eb439081491766430c2b68b891c763dec55e874915be09e4059802102493dee2b68b89044605241d681030cda093472947498e422ecc861856d17123dec1e68149075a2ddc0228031017a04ac25b8bc3027a1d227bdce3b04464dea71dc53f0a8201b406a80e301b62b7c5e08abd210a10cc9c0456d82920eb45bb8045006217242e8853f0a820a441028e3b051204940108f7b0ada01b406980d7078a2d345e08bbf027246522b6c149075a17442e482911c760a242b681249ef702ec05a4e3b9c7602ec06380c1157a41ec56f4e3b96ee00c435d8bc91c763dec7cc51a787ba3cfc35f8bc2a1872ecc1d6927e86531864194508b8a6a06ba7bdc13d0d7a2f0a3a4c7310e0d0eb61d6830317651cc61048328875b0bc45bb80450e921cc401886610cda199c29f8659162e0c7c09880e7023a11fc8548b89040a2f1c861851b00da02ec8d38f7b0e0e2b7c5df8265075a422a28dd1b10a3646d656f81951699430e09880e7023a11fc330866d0cce14fc32c807102ae3dec5e190c3177d469e330866d0cce14fc32c806d0176035c7bd91a70e0d46c628d8b4d03223d9459a451b835e146c28f8bc317820f7497350a9a1522b7c13c8e1ea15306545a68bc702a6037c8e94f99808a082438343298d762f22005c00b1f320c84330865906521b027ccc3210cc2196439ec1550d81002e06f800b04c2089431b82a48017002c097813f02862d345e183298a663bf2005c73d065242a410380451f32093455e802f0e0e1be438a870f03ca002c04b4f99808a2d8c8da81b31f310ca619482f105e63a6c58b50a98a7a14fc1e693a5079a2f2479f938701c618ec85451a797820f445df432986421d8419482f3162e2bec5b182cb0276469c022873d236214f429f83cd1c764e945e44e3b879a4e1c1ea848d891a2efa3b0c66d0cb20ba48e1432995f604ec1038b6303660b2c0f2870f0ec20ca2082c0e702091cf610393a916c606cc9d7873d169a1c3c9cd81e5162e0c8c9d880ef01ee2bec59a8e3b0e521d0c83c53b185e20bcc7f68b168e7b1cf49d48b6320f20b1c5d253af86de2e929d6c27920f54ea69d48b8927570db45d253a9864219b432c824d23862e9455e82e906de03245a68bc1029a4e9e29a8efca74b089431b85a6a7470dcc5c453a19ef62efa9cdc20705e6079256bc0bf01962b5a9b6c5d10b82) (ReplayFast.packedGroup 6 0x2db49c28307041a2c340c88b2880b72f7c1068b6680031eac0028713013600f4000805b234205e459d8191163a4db40f3405b80020f9c5e6809b000a1c4c20f8bd3019a2f7c29e854123aa2c0401890d10e2e0e942068425089a2b0a000c09b000206a404d80010f560014389841f21120f9c4b08077028214f42a0805b00621c1c38a83a5000a1c4c20f83e70136142c5ee8509028200f4330866b081a109456081cd095a134457180490e560ece25184fe80b7026c000850b0f560014389841f21120f9c4b08141064214f42a091a9074a12cc3988ac1081a0ecc3834001800a14f42a0938b000a1c4c20f809b0a7a15043a48713000a107c84487ab00ee0f9c0008961013605041908abd0e161cc43c7870700b61c543c091d108a22bf40bc8b3688a3107c3d191a1230e12cc0bc806d00e611442198b29159e185c30c8b2d0d7e0a9459582610b051e8e57f8aeb08a210cc30c8acb1efe2bca3c7c96101360504190873100b61e043c787a315391c2e3858004957b1c4c002841f21121eac03b83e70002258404d81410a7a1504018870700b61c543c0878f0f4611348d48a9d81360504002841f0a7e2b0455f84510866185c30c8ac7154e2ad428980d504461afc15284b1003a2acc13083b10b06161c3538a9c889b409404d400192c2026c0a08321000a107c01e853d0a82461c1d28063084a46b4398870700b61c543c0844d17962b048e88b39013212b40008ae309021cac58d4731806200cc017873115512586391844f23211d268d491ac80ef001429e8feb01360014389841f17b203340a090890a7a15045e880470e922b2401787070e2a461c1d2806d081a02642568077016a2ba23a4c0050e261c2e29e8541235112ce57f817916710f9e1f38004839b026c0028713083e03140e6870b00f600bc29e854121a21c5c25947418a7a14fc9b585a68e632ac48d08ab683cf012c0f34713800a46e4389472f8196031455a4723808e01145bc47138e4600122b6c13f173502c606691a281370014058809b230e42949ae43a1810202240c6409b813614b400287130163026c0588005074214b43a443a18742148457343a1a71206bc29e854100da0e8204dc0b1000a14f42a08ad123e6026a28dc53d0a7e4e9204dd1b916b215b45a0820d006614fc2a18b5107be1cc47ee8b5301362d1439780cf0a361d046ba8b0b12c208648e64961968641e41628e828a370724593871716aa14f42a091a9074a2abc206807b2195026e5a8809b01922abc0408ef2813715b45a086bf168606cc06a87311fba2d4c0e48b5916a20f7c1068033009200f42e8866d0a86150404d8aaf010200b40778b0b026e43bc1788b4b06a20d9204dcb43008a2c9c5ac8b5107be2d0410680330a7a150403d809b0e0e1c54259c4b30749026e593807b16863f745a981371616146c2068e83058a026a398cb5916a20f7c5768731155e03244b08abd027604f45a38dd916a52af62b68b410d7e2d0c0228b59041a00cc29e85410e0e1c5455e8b272716474255ec0d5075a2d2a4b0c7310ada4dba398c5410a7a0e942128b548e5f198432c84a90d8115b655e8b5923722d4429e8541043e464c8d082c515da3f745a9813d0e4646a401883df0ba21704557825b019242dc7cc856d16851c8e2e7872e87430e842e785c101c2452a389c0d321b2461a058c0050a7e02c47198713230e0fac1e385210e920012389c53f1c662d3c21987128163001429e80b10e463fac5a74723800a46e439880048e1714f47f58bca81630014058871323721c2c0be817f0e451c2e95691b917b20f541d48bb515fe19b429f85430cb21c2c3ec938f15be2e643b08b6505d60b2c4b04adf81be14f42a083a517aa13cc725470b80622f6402080a9171647041088fdd17a604f438587170a7a15041d28bd5081a10942568ac0957b3f743d5c6610cb21b02386c1310e1918e629e853f0c711c4e8dc8b508c7318e4777444f860e4e12058c00507a21eac5aa92ad0876030c29e8541230e0e942068425155e01e404c87130e3a1c7c3c080b1089e098430b90cf23c11eae002843b0e6314f42a08731074a1c8c27987499e92461a398c5cf03021cbe7e3851a8e47173c29e85c10a824d6a390c6170b4d146e29e8541074912662f186751d990f9e29e8fea878f2f5c2198bce8403012c07b82e882af11fc2584005800a2bec5e383c708fe0f9c5e18201028a03bc24c8bbf008e0f4c5e2817902fe060c59a8b4d157a050401780c5238e049438b87ab0e1612c42858bc102ae2e5c8d083070d762db2246c6610cd6012c02784a287cf0f1c5e3848b04010f1e0028afb215e080658b8bc5000a2bec0bf820116990ca60249014841718ec8714201800a2bec0c88195166a072456f41e781de3aba0e4c0492731020e29f85412695002e38a91c4800b00140418b970206083c1058b890ec22d8a002c1e71782020c5cb813b000a2c5c073832902121ca40058743019e146c5c48b7726c24e7a005c0e700862f040418b97027600c429f85410e461ca43978ee9079a3cfc1e88bbf078e11fc08e82f105e64d645bb400583ce2f040418b97027600c424683e70e52002c0028adf00821c1c39f820116c60b2c084800f03910ba62a18541006e4b52100c1e71782002c2468083000a2b7c081866d0cb20ba404181030ec2))) (q (q (ReplayFast.packedGroup 6 0xdc375883886eb0b8c03280670c2e15c201bc3751ea600da255c813262900de01b84ab10261bf4866884a89574c5401b4375895600dc2ef887b007b0d5c2c24037919200e401d86390cfe38a431c803d1f0a17b401b85e705c61c2c1ba882310fe182c33a8fc10d1a3d0442d4375806e179c01e8f8505c63d541ba82290eca20c2385c35710f518e601b85e7095618e477a85ed0e163d5411c835b10811c2e31c84ab006e179c36a8573100118e633b884a89570b8c4164037806e2324445803d0956178c2ac88bc8957212c33b86391faa12aa31cc2e30d1220b444b88c3206e3b0c29f860f10f63a9c45745878c1e403201bc03b007a23242f6874d006e223c7a9837506ae21da01bc03b007a17b401b923524364aa22c2c22d0ec915ce6fe90348ae30a9491a453183c63d0a295c8170f624bca1bac039007648d4172829106420dd228bc68d06ae1f2a28ac68d203913fe2fe861c876f205c37342e3876e0b8c46784ff1e82212c33b88d51e8a23242fe85df1f7e1b5227fcf4110960d6482d887a8967010c38643b7896600ec01e83b7117912ce43184b30a2a13fc43d451585c63d4c467884b06b63d6a27fc8d51e8a23242ee909d05c6233a259c8011bfa2354431868d09571b8446a8609112d11960218f8888bf192475144518a723c8a227c5df0db111362f3845e884b065c652441f99ae30c464c43e79ff63a2c9ab43b78cfa3fa21d6c13f18e90ca634f867f0562492a171c2350bee3d5213ac04d0092175c2e5828e81a312b4219879e816309d45f880d1008a32ac2c285f90bda17cc1948ccf075a0f941718cc70162224a1d6c0d10be617b42fc8041183a161497b8cc1075a331c06b8464875b16140228cab01a217b42f98329199e17e413a8bf101621044449432984360fa42b885a684eb010460e827523910b8e1f283e3198e10446604275808230740228275195503460208c1d008a32ac068827584fe32fa068c041183a09d406880d500d6011465582e303ee3ff40de825885c7010460e827501a6329406a8cb1008a32ac65f830106e632ca13ac041183a01146558585164609d417140b18162186465842e381660094011808b011a15cc92d83c484eb010460e804519562c8c59082830169073613a82a48163185c0228cab0082307413a821722fd0206742902703ed003e02b800f01022c2c0c08b1e8103003c040805702fa060c5aa4081801e015c040817302f62d5204dcb45018242945684081801e015c335866d02020144040866b0cda040400781810136065c59e409b830201445724081959a2c9a028c0370a861504194400f8ba2170412d81cd0162072c041809b010202f402b80bb00020e4429e853f00b60eb400782f1273e392c5858ad116a62d649c68b4f09022d2c54382790f0a3e9c8d08184801f0eb404d8081017a015c05d800f0d7e392c568400f875a073402d80b10396020c04d805700a2015402980bb00020f9c7258b5316864e345a7837f09020edc171878d001e2eba1f3c3ad0136015c05d8e4b16150eb60e6805b01621eaa0e5c6610cd6072c25141cd8136020406380bd0192015c05d866d0cb22d4458d8ae317161afc5bd8e4b17324d8417981af029a2bfc3b082eb16ca0b2c49f40b1839a0204064805716a2055404d80b0839b02ec04d90dd03990c1e00083910a922d6c8bc82f3161907361f8809b0102031c02b80bb168a18ec234409b8102015c04d81cd0a62145c5ab41cd8192015c2998b508137020406480570cc219ac0e684a30942026c2908b50839b020402b81cd060e0f9c1d68b0b0a562c7a1f3cb530a562f6a1d6c509018e02f402b805100aa000429a8ad1168a2d3c02d86bf06fe12049c683b70f121e9c25543078102032402b8b5117aa14545eb41cd8a7e15041e541cb87ca4632040c081157e2aac02b8aaf03962ab40ba8ac4839702ec0cb8abb154e026c56080b7019e09e455a40818102015c5578ac703962a9c0e68ac1019e2ad435f8ab3075a0c1c28a8ac4875b2aa4555866d0cb2054c3b08ab726c22ac417582cb237d0c1e02b80b1155d073602b8aaf0102014402a81cd081a2aac55480e721ae00020e6caab1552039c8568ac309020b820e5cac700ae2abc05d80c301822b0455a851f035e016c330865902a61cf2058c0bb035d020602b8aaf02fe2b1202bc081018a015c05f8aa7235a2aec13c8f34810303340408057016202ec9d68bb48103150c02b80bf0a7e02040e587d915b9072e05f808101362b84000805700b62ba41268ad30a9201540298ad50ac6161c3ea873f0395055e34682af207502060408ef300ad026e29f85410519016e1f9863880af2b5c852872e800b18d42344001800a3f7400292ad0f56000402b8bdf00b608245be810b270901de8ce824d16d9015e000805704121eac04d80770002015c10687ab270a0c040858b6080ef01dc8ce8b0f03222cac0ca8ad5075a2dd203bc44f233a113c5ba85d10cda14fc2a187d924420c0c1a88b2b06c2064c13c8ad480af01dc000805700a61eac0028713083e422404d85d10b82463c58381cd23260b141838ac904b642dc3d48bbd07ce055c82b43e7964a2cfc0ca8ae9075b03541d6430781361eac00081cd176209341b88b90839b2db49c28301177901de00087ab0e26026c8d08b6d02f24e141838b3f2342) (ReplayFast.packedGroup 6 0x24c421f89148e171c2c4e18445137d0bd634682f4937700a401582c2937332440ca8c28932f37146e985491aa524ee1fe92f0919b16ac32184c28beb17d4463c4f70dbd200e33b835926551fce1558355067d1bd62038aec8a23144440186d88d8f1bd4872433980d20ce21a9c2a90d8e11bc08d87f30eb6413a147c9bd132e112c4dc41f58d1a0d5c1578e411e1e20049ab40898c2608fc1af81f506a64824044828e917701c47fa48ad8dc2384c83446b7846e1ada1d1c387074522a627380f5022521e6111821f04a9218607391d8904737fc3e447b786b2208a2d7c5b30b5e1eda3bad07708221dd2424c04d036e2b2a415c53d0cfa19c240ecfbb0c951fc632586e50dce1eec82847ed8be642d23dfc2b105cd1e4e0a891da8f2308741734489891213f2325c64b10321bac98a86519da628c21a0c6510681192e40c93151016192c3c88ed30dca1b9c31f85a90da61efc525479190321f22325c8190f9220643738819101616a432590470dc9192e40c86e510323b2c49d85b50eda192c3f687910f251efe9718f4d13311e4e76589d9262a1f244fe8f4d13211e4649d905b13751bee1fe91391e75193e1ab864e842b085492c4107808a1bec08347439f3a08e415990230be6076c91345e98bd2166431e47378d8e1efa1cec0e322ca0e7423446c387fa3d2a032c8cd115a019437788c68acf172c84842d58c063ab2032c8c10bbe17ec032803300621b0c33b835b219a2c5c4048807100222ec3e987b10eae37f433e82d505a62c8484b8321054e192c43c88610e6e15fc90a85671056077c1af90948e6f1cfc25a88a91d5a234a361c8491112207436183570be22c5c45d46c3903a22244248ae310f1019636185e707fa2c8c3c987910f2a1e5c3c388090fe21d0c03285fb0e6e433411488bb22262122032c5e716461e4c3c3874300ca0d6c46388bb1bee21223e1c7c30a6d2cb610f833896570d5c37088131c221bf436b86451bcd22b646688c1115a207446986890c061bbc46385df159221e47e29356915f10fc4574b298f36406a032c5e700ca2c8a466c6ed11992c9634b9248964700bc01a9062964300cc018835925992c6e01980350cf2154258bc5e31eb63ce43a14b0d86b6400a032c79500c92bfe01780350bce418a3a1c033006a19d42a841e7a1720b343a1872910ed006600c81e6902300644084afd80322dba57dc0191de12bce00c935495db006493c41eb803207aa575c0191c492ba600c8fe695cb00649294ae38032436a570c0191bdd0f0600c83c095bf00646c94add80324912270c01909c12b5e00c91e895ab00648f64ad380324552567c01924a1116600c8458959700648f54ac980324462563c01923c9117600c845c958300648eb4abf80322fea340c0190d0117c600c85f083e700640f946e380321b8a355c0190d552af600c9148957700648a341658032059255ac01922052ace00c8eba956300648734aad80323de2555c01921012aa600c8f76954f00647b94a9d80323ada543c0191ec1272e00c8f308faf00643eb493f80323c0247ac0191c15235600c8ebc919f006475c48c980323aba3fec0190ff900b600c802c80eb006403a48c382e241341b4817311690246048840a917b19ac33186690cb64b4a457c5e71d550eae2f683aa912f053477e489386b24b62447c66f1d3d222e019933e90af1b1c99747858bba215a047c08f0f091cae21f872a8e830fcc3a048858bc6427243fc5cb22b121ee33f8e4e90ef04c487b420385660b9a083c203020d0af615e9284865b19fc19648718cfe3fca431c67f170d216e33f91048163010c05843ab8c220eaa42bc5fb1dd9212e33f8e4c90831b0c93048398cee3f0a41bc5c525651836363860c8dff17a478c42e3a4aa360a04cc5cf1959003634686fe800f00641fa82251e39000e20880070e2e0264001800d05c520c62aa882d870e47ca397c4110e5d208e37e8e11055643f42d6833e8fdf1a2c7d047d582d61fba36fc67b0dbd1f4633d8df08f471e8c44c47cb8caa196c25147a797ee34cc2088d288f4722e402f805d035e013c02481a51a5e457c61c479f809e012c23987998d2e128a220c3fb088202ac21b478f998610cc663478d80be01740d747858032090c62b478184e2387a175c67f05d51d960698e4a893705242498745024a04ac24d90f88ebf3bec3f84583803239fc76f4205840a010c09b83e10b060a623a6c21f05ba45048554749805e02f437c473f8d321b022b2c5650f3210d218cc315205e0c6239ec1a51c3a4c52398c6a50d621ad2105c3f104151cbe06291d08e570fec2ff84348e2709946af470d8bda096c12a85cd03864c32173c67f05cd0bb60a48fab26250ade33f82b705d91c2e225843f139506e612a825b03720772343c01908b23f1a31cc5e90b3242d22b8c3190fb20c6a202c01900963cda1bac025080a4b7c8c0842e85c700d420883d71f51019e2df85cd04b9019640486d88033006446a403b87fa3bda00cc2e300ca019c00c8570807317743058eed1d523b2a01bc2ab213d006601b86eb246a17b41488f550c6e18ec00c82391109006637583750c1600dc1718039003200ec033863910ae3d0417281f710e20c847ac868d0ebe23d231cc375045a182c01b82ab06aa3c4c84f876b0d0e1a243a987d111e90dd61718375106e)) (q (ReplayFast.packedGroup 6 0x942610c7450e7d2ff6684836d1a0118ce31986f092a7419c7cd463397fa17b44a982390c661b3c27e8d3f06e20dbc6e78d8f1b4a18a435886a51cce0a7c6208091071a30b24f5cec1227924fe6f18d3f0a160dc46ef863b1b1d18ce4a986cf1db608e495380a71d26063c85786330d0224fc0e981b725021d3434c831a8c6718cc7e347b587fe1ed496149e59e3e1eec325495392a620765318a5714fe11bc325881d0f76056478f818b014e284a4f0c7bb0991254e5fe894998420d6c378895313c227c44a4868b1bee27b433a85e32039254e61086f106b627944f5895308de37dc4fd86750bc644dc4e749e586b632244a38df713ca3f4c4008dfd0fe132261ad913d0cea25146fb89d698430d5c5fec5011b852f464e6843d138929363138bd08b1b39ec2c68e48944f29345134bf380020e440538bf297a318bc2ec4b5b82de2f0c07b8b5a87eb3224610819519a9032e1fa83f10c79031e0658d05018e2fda065c0cb018a2ff21edc00107b60f3c5e84c8b80922b32643c1a51a4531ee62c819319dd2e6621e8b9898ef0a8415180748a23179c21e85108a1f06942874089933e297c044891e98eb132c52d450f8a1e1c048244c738db2233436b4c6d8cee25aa329c68d0ca5215e7ad85e310ae2022632c33500e9313e7608e210dad312e19188229867163c5c34b3f90261fc2138c0d51eda09c2216cc330859286e8fb8cea84fb09f470f4a05967e286c2228a04986710049214c258bbe3b9a137c26f04f6176260ccd3f1996065462c4b3f8896286a59bcfdb0db1170e2e185d308552b5e56b8c33193a065c66c4ad795ae30940ca8c8c95af064c0c88c1893732cfc4dc8b3694834b1c56b49339482407c4994b4188e6388a1bacb411895000e0648002814302841ba40d187a203421d5c023075530f66278d1a83fb07f461e4ba3842e2e8a1d6c13907592cfe0ac8b3e968b0ae45a24b8b86ae47e208ec13102392c9609c8b8a8fdb12d4592420b8a5e082a2d0c1471df9160e2d087ec862b0c542c1420580660812302c03126211596302856481a303240684ad38cee41b21e0c69b07812b3e33f8ace8d571b3c3554a438bf22b4a340c5d70d01286e521843f14353186895931283db07b418d44119bbe30242088dd497b32f646d04c5b9d463aa427f4c579b9249d46c24c4b9a86341c30c8d3498830d9c84c836885370a7414d8074987b3ff40ff82b505cd30e61a38364986b04e463b47ed83b21fb2618c9cd06aa258a5cbcb971a852f2e5e58c54985b19c41a392a29853136c7d64c27a15e030a584c18124312b365668b08983f17e412d4c1b814e061a0d9c5bf25dd041e0d981069733307c60d81931731306e61381911835308e61e8cdf032e329a608c29304d52bb65768c23032606446084c23985a065c64a4c1f993e30d40cb8cda8b2f165c03a47138e26360a607c4ef25452fee26884f897eb3db42744bf38b82173c2174bb58cda19ac5da4beb81de4b725f4c35712892f066828d1906da343a5d9cdbd1a6a0dbc6d14ba384e60a9244ecba3113a2d2a171c2e31b3d2e266928e0c96832ecc5e086191962064467147138e26314251ecb411711286682690bd04a339ec18d4249849209442ec4a03940628f4501843f14312f962e28ffe97bf16fc96543b580024e345688b51169e0ed45574bdd811a02e25eccd8506e6348a5ebc023011645da125c25304952f1e68e8bc71b352f2e0c98cec85972f5c5e58c7b059635325ebcbcb05920b1c6364bcf8bbe44c433b93489797352463982cd1b29011e0238045008231020b7c02302dd2f260188035005e2faa5accd2b217a2d625e3c36f1b592e5e5cb8c5a978b09e43ee936106c12f0e012922c978333c40c88cce82df009c0b74bbf8b8e4cea5dac10111912ece6768191198d26f602189bc96832d046ca83711ad52e266818b891a152ebe0c88cea974b028c03a4b5b99c200b25acc5430ce12d061b783731aed1d260b3802c8e3f1d2438f9084937b01140208c0e8c47487c62543ad8eaa0eb220fcb5b16b1033602489bc817702ec05f804900e9030e20f8b40817f02fc06680c901862f92066cbf5017a30d205fc0c5019a02fc5f4401387aa004a310c1ab035a01d22d4c6230b5218825c8c5c30ba610b248ac61324b9243e09c8b90851309047be82889217185c4858915121d0f8e02783e300e92e660ca8c8e823b039c08e4b97832a333a5c8c13d026232825c5c133028231825c4c36d1a2d2e1e2f98b7b8cfa389a5bcc17b04b52dde0be825a8cd319a432f83f507d212725b7c01d09f12db6186812496cb3444683836d1a352d8e33f82db0ce12d86022804118552d6e104821319e52d6667e82071a252d3610b81f6968b0b044474b419916335c0ca8c22883f107c0c98191182d2cfe59b84250322307259bccdd084a30ea008cf2f001200443ba400387ae000a0abc15d02ad1e268048ed08eab04f40a0814318c91c7627c847d2416060c1c3842a80271c3c3c48012800b0fcc00243b5879e0dfc21990bf076a1d5438e4b35a1f244ea591c48101ce0b82590cef702ba3bfa3f7c2ab06aa19dc3f74b178c26484a212c19308492bb660f8cd3032a321a525c29109fd270e27e8dc8935b1a34344868b135926fe6738ce908222fca4dec0d500e90c56025804d062924c671a9314922b) (ReplayFast.packedGroup 6 0x15b457a81c922d248ec1738e5902f22b64585800107222d4455787a7169e03445684b0b86de2e7256cc00107224dc45d48ab915b203445d34af58ada0f1c37787ab0cda39a48c4937d0f5619b4734918922f6080457e936926c20d9444e456d878e1eac377917b0ba219b42e0856d05ce08849a0825b10b62a9c561d1a5113915b61e3856d0ba219b41a88e8315862bba2b6c3c70a12000459d81890a262d5c1b78af51736465c59743c7878e46842b6937c95ef46849be456d878e05dc37784b3065e043c0288e9b159912ce8d0814f0ba21704741937f0ba2170419884b3159a1afc12b44b38ba217042b68256878f00041c886610cd6199c29e865909661aec9be821f16b2042c19b818f030a144c72b83c711370d945dc43c78cd619842508afd0092013c1e3916d113512ce56283d70a12000401a83910cc2172433586670a7a14fc2a186590d762c3c100800f15ee087c5ac810b049a0b148ab807716161c1c392817b014612cc0278f6505d22bf497280e506d6042457c4af7961e080435d8ac507ae14242a1817b26d2083457b86bf1afe4aaa57bc20100ee12cc02782e901ca2bdc5b38b01163a079c5be4af780021eb67978b0289671eb45ed420d801e2ec457b8b5f162608342594b438cda2bf482d805f1ca52c3e37785090ba219b41a88b111ca206242899369161e088c8d282ef13712c462e485d10a7e150c085824d22ae2c4259dc00117562bdc8cb8b3095874d845614b159686081c5a34ac386ca2d2c5998191162903ee0a183d7000200d485180ef215e03ec23f8723158515b6330866d063e46945664143828615b45a94ac3a4d22b0c5a943d780020f5c1ec8bd296233c841b18b0e958b47548ee4ac3800200d438392690e2a2f4c59d872f158500460008bdb17aa2c0c0088ac4961f00045db8af9232e2cca573c191163d108e2118e5a8f5b000401a919107b2003c77487ad1e59050e0a18141168d0f1e1e38ae6961701140218b0e827f018c02e846a826b04fc5a38135161504fe099813f162130be1b38365061e4b92609c6cd1cc12d062818b410a092f765ee85d887eb0fd46098c2f032e325a609c1930322304a633c6cf047218c42ec4c5d8cba458416c4bcd9a2a32d40c88ce4879f0f3c1ec8bcc8f433134389ccb5032e3392102c3dd0f42345a060c7131b06357c6a88dd1197a31446e580c1040906f60de9290986b317409f8c3498bb343c09d8c6883ff3ec492681fe8cab128432a866f15592c966ad8d7104ca313234dc49f09421a6c1e24755964a1d52555c49f009e2aaa32ac6550cb61282614c00116062cf48cb8bda8eab243c614813718b90eb61d687551a1a04ec09f8c669a53165c9084ba3849a2e8c0e04d25842249ea68fc4b9096e01d260ac39b086101060218041182934763468f271c79165e2ca85969a331aec7c382d89a2700746894a0584323a12499ca051265345e1ee84b09a2708e42fb8bdf17ca176265ccdc1090232e219cc06b067106e62fc81b8931b38443f9490593b2263448247118e224bf2512c43d1449342e33e859f170e0fb436049e388de278a683cea91f05340e3d884fe8df7056437d4d018c26499a67ec61305152636864898c99e74c249174c11845a30423fdc14921f50d063fd8e8b06811dae3b592fc96e7163c5b9901690af14e442b4cf18cea275a3f5c38901210d0e3f5921486830d041a1480b8f76202c82c4cef8cee113213ac409080e09d40164ced9242282c9928a2c890b0bcc242456587621592675c1df01520a12674c291204d2dce5b98b8699cf1a5433e911a99a745f43734b6599a62d92671c243057e070266fce410646435238fc0410e3d2ebe5d78d2299a7334c6cc83731af930a6592890f18cd00be017800b0e0d22ee45d910681ff03fc6144cdda456360a2cecf3d046a45d22cdc59d0b3601d266dc5c50b9618f265fc0e11c95314e6298ceb032e32fa0fcc59103f107b6331866f03d9336634c8aa098bf04dc09e8c5e99af367468f83731b013356137836699a70dc41b78d6e995b18ec8334c918fa21bc25d7ccad175e3242667cbdf0729332e2e385cd0c790c2e07c830b02592ff65fe8d1499831a943588149237932ce92780f3229d32c631d86f0995b064465f4cab903a4382652cc53197e06546914a698cee29a25c9c3a7074a01cc5c943b98772066232fcd3d1a59195e32b865f0d8132765c381dc873b0e742304afb8d5a1a84338452b8a564c52513c9ad0dc128165028a2690ff1a5443f4aa18cfe44524f9c2bb063525b64d686e4929319d433b896c903b0fac1f2838e8c6718cc57e86330cb217046f889f3175a252440e49f395f618ca4f1c5fd08ce13224a5c67b225518ce6f98632927f42bc87f46838d321a0a499ca05154118ce378863315d224ca31cc1d30c7124ce49f893313c627dc4fa8ee510261bf47e989f31bee4494801894a926718cc64e893f0c6644941ab85051265327e11e9328993b14145658db3046e0d9c1b28611053e327445a49338bda2b2c01182b503a2391c7e582e7053e3bcc7328932993b42949024c65866e319264cc337066a116a64ad26505cd323e6df8d190a1636ea616cc2d1a7d116e22d845500e932360389304927f24fc2828dc299130dc45e0493f8a0a24fa620c237005930b66ef850b1bc50946932869924e2))))) (q (q (q (ReplayFast.packedGroup 6 0x332469d411f8b9610240f98576821726e48d28374820f0004610410180020acc8a7887081f7286c69140f58bc2316a072cb4d03fd03563058710813719bc5204083855e0d1203dc3571c1d015e7528ea30c7e0ff432492b10985011634c8a18807f03d438e401b803616da01acbd71f2d00763498352803716c42d7401989e61a1a008c3d31645003e0198106800f13c42814001801e0004299801080030004007878d00021234027804b001e1484003401180021e340074007a2da22aa000c007001e44240004007801e0004070800700221eac86987408023001c0078cbf0001001e0008535001d0006007801b003a00d400088970ec100060078019003a001c01a80110b821f4457e866d05ce00041c8853d175a2e745f18b6926be0b1c78a8984803b004400e80358d7a006200dc00f0a660062008c00f0032055429380108033003c00c87ab006a146c0388efd0036003c2908be0806b17043d5800f0ba219b401a8e692312095a01ac5d10b822dda00ecbad173a0db45c7401b8032003c336817f030239a408f4019801e054c00c8afd00363bf400c8afd00361aec0078521003a047c938889a803b088c007866d049a05f40b9809f10962ed41778bb880371aec2e085c90c7a32442e085d10a12096c2e0800f0ba205f40b98b1104ad006600781530a5a004677e85c1001e17440c0825a801f0044041801d00ba003c31d852f1d65003e04180190cda006c173824d00221ae400e804d01f6013c1ed8001006a00fc025800f026a1c1c392805700920ed403d8179008901ee0008035001e04d43838715043601ec1b78ab68037020c00c80110d72007402680fb009e0f6c0008035007e012c00781350e0e1c9400d80578ec6013c026804b0cda14f429f876105d62bc441f885110a60c1c58c8ba117622184583401d803a006402b401d8022007400c80830cda05e40c1809b05ce216c10e8aa701aa347c85780e481f703ec109820916e103ee5d082071701039604185d10cda0d4400c8ac3010600649b092fb1139026e00e8183023d01ee0008ba915721cbc598401d8022006404185d10ec20074749820a803b0064041876115e219b400886b900020e4433085d10b8214fc2a18f3f003a06240c7820116ba2da461a8b7f001e222a00ec01d0032020c3b09390803b007404d84f900f6004433686590cd619842a1854102ca49f404d80e509161412072c09f1769026e0088019010612f425d8afd05360d9c44e408380221af4577407b8a86150427c8165030901de31d916280b7069453540198d7a0046008805700b605e400c405b80221eac03b807b2316016c577407b80221eac3368e69231200640bd937c80ef00443d581010cda39a48c48af112d5006600c801100af2d54022cb9d06de2eb200cc0110f5617442e0801900b6108c12d4019803200443d58077044a18dc28d917b07d2015c022820d00020f5c0418b51164e2d3c03d837f0ee9020e08f810f01062a9a02bc011003201dc0c187ab0c6e45ec112811f021e2a9c35f8057162a020e8d28b6a80af00443d580770a360fa431b917b0032060c08f810f154e1afc39183d70286000402b8b51155e03248d7405780221eac32c866100ee18dc8bd81010032174433683510306047c00e810f154e1afc33580010722173c2e0842b09f249f48b385c90cce015c07d8b6b1d362f1203bc01115dd01160c1801980221eac00c84230309006600887ab0cda39a48c48af10ba20d44080801d12d62d245f48970802300448d083cf008a062c022801116aa2cf404f801915cd0116008818315ed004603b8b5500ee063c03b8ac50022011402b86bb000200d41c886610cd6199c29e853f0a86196410081cb010625841e380e5043e2d64085824d058a455c8ce809a81cb0404008807726d218ec5f9846081371c1c3928bdb160642cc58f4077803a00440808cb104b2011600e80110202061465886bb008a015c04d40458ba219b41a880010722198433586670a7a14fc2a1865926d2087c5ac810b058a455c1b28077177a2dd45db8b3315f24e1c022860480a3018c02e8462802304041eb805123160724008800111720ba407287ad17b50726614805180a2040400083910b9e17040e4919902f610ac00e8bfa84b317442e08b788393014408080010722173c2e085430a8205ec21588b902ca2dba028c1c90446061412680db0cda061435d8001072214fc2a0936d00a2012c0a484051192394c1fb82bd0795086e00091c523be2ce2106cb05155d07269b9810126cd0146336866b00a1040610687ab03921d04110805b020217442e0821b0402096210dc101041a1eac0e4874100c21474408821b2146226a106c101041a46841e7c17726f908362848ac50d761bbc0e484b3079e0404376851d0446038c152818f0446000401a853f0a860804126800f03962d0c041896107b645b410689e717721f6403b8e81210d12ce1e7818f0d76072428e8ac50202142400080350722198433586670a7a14fc2a186590402003c0e5808312c20f6c8b69369043e2d6408582c522ae01dc3838e810e4a2c0443b8b1c879f14a40e44101839204043d5874100b608849b441018dde04048d0936d0032322c259810f119104060e4852903110146080805115990f1e1e780008393142433683c70f561bbc8b3936522f6) (q (ReplayFast.packedGroup 6 0x29c11c8f8b0d023a847498edb043a17e436780191c0e385c13782b925061d2200cc0a704723e2c00c86811d423a4c76d821d0bf21b3c0b38811005a4a9c137839b1f2a10ac32e839c80331a0475082391d263b6c10e80a7003213cc0d581b303160e6c388481182c6059c3a4802d0c5630523a4c68120ce0a9408980df22a206141cd874885330a6453247fb94ca25cc1ad844c8ea325a43b3899e8e0b179c4a486d48c9f20a441d883d105e3b14413464d983a2fc466180d1198d18166408bed19060344605455b8c0e078c3a8441d878e3a3a12fc3532156156a119c71d0a6d07fe0258f6a820f49940838fa282330f1c096401b94de0464536801b1242182c0ff89d504be38140ac816b0e0a296a08cc01b03fe275445c8ae114b604644098ebf0466282c1fe8e0502b2131a119c5f703fe231c4ea41198dd64c54535401b8c0a29b4375860514da10744b585f703fe275482d89a106460aa4537823f2602296c53585fd21ca347440b8815102604643ae8ebf1e86193c6488a6f03fe27543028a6d20b62684346841d12d60aa411f930114b6098412f88b3116e13dc00d8a0b0c9a11c41fe87371fae06d403f82328c9f19cc3218fd11e36282a302c1ff13aa181482d89a08c0b29bc20e876712d510760ff89d520b62684537868d1f3a056445c8f9f14b6107450583fd1fad10761598fe1254a09ec52141ff8c0a2684537868d055e1074535864f12d6439440b87b103fe248484f835714da2e1467641ff8ff607fc53647fb8c0a2684537841d14d6439411a88170f6217f4327896b04be22148898a6683ff28b4327896b0c0a2684537841d14d64394409855f14b63afc0ff476ba18a17dc8f846058c9e25ac20e86f10c0a11b453792af0abe296a20eca6f1e660d5c12f85851242107463a464f84be193c53690fd10021dac537464f8ef6296c1aa84cb14dd19167ba84ef1681190634b851a883b1b343b587e710021074407881b0c9d10761ab825f0daa31b43228f5b14ce0cfc11a841d0b6a19023b5cdfd0c9f3b4c5164641a22629aa306c357045a193c32086450c1a1daa3fbc67526911f7e2f0923e8d8f0aac1aa85fd064639043638d1d0eee491a3a7c7df0e9e281a3efc7df14121b7e98084f10b8e1b7a3fac6eb14211f7e50389c10fbe157c504874f8e9e28023efc955140e19ec1aa868b05561f7c2dc846f1bea28223efc67b1bea28243eecec114011d9e33b835b0ece1b5a3ecc0570a6d1c9609680f90e491eb61ac93330f6e20044098e148d273f3c34947ab83a209622dec5bd0f763c7a3d3d0cf21c518fe15a863e8f0318a4174477598ee17b411c91bb04b608845d24763847631023b0cbaf1f6603ea3a2cfa718791d062f385e314391cc633a8a708e5f0d6c5f447259d3644cc73447238bda0c1a00ec5390cf2007238ec6ef00ad1afe1ed8f711e1918fe0e882e684e319f42c785f31d9107fe0ae934283230d5c1ad894e80af13b427a805714c6015c2768a610322015c276863f0d7e204c37e8fd303fe09c2388c1630e9118fe2fe863f25ae1c1e4008dfd0d7f3b4c515463f8c7e2cac4e941ff8e8629720c8c05709da299202bc4f509e6064435f81ff0e5e015c98c89da8d7f064428984f309ea1c1c53d8a130bfa0ff47a587110d2e4c5440a88130eba3afc78d84c708da19240ac84a107a6045435f904f21da269a383c19109ea13cc38e870705721c8a38ec0570e3a3a9482d8916832313d453f819109e61c920c8c4f514fe13cc50a8a7d0322416c49287310cee19d44b9874314e91cc64578a34832313cc0c88a1483ff284c1fe81fe8e5f1cbc50841ff93ba05740ff472f938205746124725942a179c1f389de8e4728448298c248e0f1c1c508900502b2309238ec0571d4a1f244d242598d2e2aa41e9419193521c744b9825906b61de4403880119de06443ae8ed7263a413a38ed00502b205e47fb8f5103b629d2388ca5700ae295237dc67f05660f4c556846d0df51c1e5098955142229a44c946bf92de015c4b845bd8a76181c2de468f997236e22b2c68f0ac91ad629d822d0fbd00060008c128d2700045ee46878002319a341c0010ff519c60008cd48cdb0004660466b80022d8a333c00119b119860008c9e8cb3000457d460580021a0a124c001049117660008a4c8ba3000455045cf8002453a2e4c00119651706000894a8b6f00045ad426f800209ba2d8c00118c116be00091bc8adb0004607424b8002092a144c0010511150e0008b3485db0004176449b8002126a2a0c0010e6114fe0008780862b000418a42478002091a29ec0010e890ca600083288a5f00043fb452780022baa28dc001249512f600093128977000495144b380023b82246c0010fe9122e0008ce08847000472e43db800245ca141c00105050f5e00087dc87a700044314085800202121e7c0010d690b5e00082d6860b000418240878002021a1e3c00121f10ed6000903c86ff00048954375800241ca1a9c0011ce90d160008e7e860f000473342eb800234c2174c0010bb10b1e0008670857b3b2c52442999c02277a138d0cd12d1096686689728437184497c42138d66076c35d82e4841b009401584070ff9082e4dc80fb25ca0c341b2420180620a620ffd039098d07ce6248c3f05e6305a0e5c2b1063507262fe8fbf089d050e0008270826b) (ReplayFast.packedGroup 6 0x4d3c1488cfd130d0766783933912b6172c6748ee2836307644b181d9120221641fa810d015e06c427d83c312ea06447c18e87182107661aa810c83632b54011839c821b25444ff888703622b54011810d12120e74618410d910e25440d88ad5046e008c27691e7139a0eac02c830d13fa07bc8fd92c504d60a140e985bf0b962714126923280ef0fbc1aa835b1862098c4e28367046a0d9427688870d9a09ac4fe85ed07b60a7c45a861106960f6412b8409080e137426c88370146429461792e50a4213ec73d81d915ba45741e58189021a46ac163859b08ba032c03b426ba62a205c3cd872b075237ac4ec83b10fda27a2131c3670d9a100c2fc8671254906c61aa835b139a0fbc27d89e91f06205c3d8879b0ea60c341e189fd0a4206c448480af264a0a4c13589c52642098a0d8c4ed139a13ec4f4823500b2103426d83a1036227121d0c6090bc210fc1fd8e9125d9016636690a500b20a747798f7f1eda0e840c5814d11510f0e1e183cd846a0a7c45a90a51e150f0e27683c3214a3e3c838818a87870f341e143efa6ea4dda1e6c4ed06b60d541e68908878713ec276839b07ea0fec304800107de183c1ab89d9128e0f0c47f43f5a6ea262a1ecc88715aa008c1a5836712120e7605c901e869708dc45a8611214a0f8a186c9910d1a403c40a875d209e418408a927313d100061ce80a3013e0d2c05a800115aa08dc1f183d906ce0d5c80f88fe80030e74051809f016a0e6c36685ed00020f6c11a829f1e164b9426e852106ca0c0418683f506da2bb2000c4fb0c1213b41b383ef06ae23fc37380af102e2b6c4208521081a08a4000440d984e06221f7c3cd12010f664b1898b07360fec1ec834b15aa0f8c4808367203d0f8e2f6829f25ca06dc12b43d989da18242e586110c1e38fc480898712ea0f0e1d88f83075b2ca440b439d873622d41d689631316240430483c3073a44921e1c3ad116a24041e18962875b22d41cd835726ea250c47f83ad224a0f0e27683c31f1e0d9c1e6c0af18a10f0e276818b20e20d9c290901e875b18242f3843d20921b9c3cb88130f161bf41c88f3b0ab233c21cec6e71ed2205a1cdc5ed06961cbc4b1895b131613bc20180a7254e3f9494b860912020e6c89288f502b21b9c40c81a50e72390a1cdc62b17bd0d2e42c835710850d0674d818c832306444c442eb90163c7a104c7b9102e117c26141e987fe07a2103ce45068108163e2932683d30d5c0ae8e01100240fc9a4876d0c8627820d8c40324ee450a0cdc44b0e79054606c81ae826b42940c2412f81f61b2c5ec8e1f0bee050a092c41d091e3fe207bcf850d660fbc35c911e818b0ff44f140bf81ee3fb205ec555105a19aa055d15b030902760a890af1d3603bc7418e71090e174202ac05521c101f60a78b2c80ef155c1fb405984aa2f7c5f2859c80ab47247b883da80a71e3c60e4019808e2af42818019004608e487981630bf20e6c17580a7008e014c1a58edb00aa16840c7841b08323bcc74981b700b2069400d40599db61684053818f09ee058c11c8e93043a10342d08b6100fa1bc415186371a4e107c02c8d1f2419016605f83ad1c1a2fe202acabd003208e474981d3036e43cc2fc80231db63bcc1cd816305d6011c029809d014e01dc0ba80bf083613dc02a89bd081a016409786f10a0618dc5fc8d270155016600c82391d26074c87985f900463b6c1cd816305d6011c029809d014e01dc27b805918ee011c3784059957a006411c8e9303a606dc1a590f30bf2008c76d8ef30736058c175804700a60274053807702ea02fc02a89bd037610341e680591f360d7c28190cf17f231ac31b86bd121e02ae5cb8e0d041233ea02cc0a70bf23b6c03b84f700b1027676d80a70832063c31d8f0280ef063c21680711df9016611c8e931db6087402c4055957a00641cd8023047243cc0b185f905d6011c0298edb1de63a4c0db81bb0056029c0cf818f0832106c02a8edb014e2f240cf80bf031e13dc4de840d02c61b3c28186bd0eaa1bc430b86370b9e04d45cb847d08fe069493d82050412358a02ac01900463b6c7798abd008e015202cc6f1254e011494040558a06188a029d0f31db608e474981d3014e058c0bc8113173e01c403b8428808f0064011823921e6058c2fc839b05d63b6c7798e93036e074c0d8802b043a029c206850909e6011c90e8e830226053c5cf920f00e204bc21484570156169c43f856108fe02f4029851d0c45014e687805300aa30dc6508cf9095a0bcc103874b0e2d0156258805900aa0f6404e8cf719361c5c179874a80a71ebc3d487470e2a02742568053185607a460640bd97ee02f41b78c00817b2f9c0ca8bee815701c405583c3200e39f2055c12f137a147460480ab0c46107c5c440ab818a02f461d404784723a4c00c84f3073643cc0118edb1de605640db802b043a029c0d681ab02e2188422c842921620f8c2bc86ef035a06ac11c8e931db6087405384f308520f8c1e68291081a058c152826120b64e4c0928047033e1424290877d0c0a19340988c091aca066c1ce8e0d0156032462a439d840e08246d3419b946a25b440c881b0e721c0c0cd837b040e1c7a1cdc0191db60d2c11c8e9303a60874053839b08622e5413d862905490e6e76d827b04723a4c10e80e30c560a9200cc01902c70b040b18e168033))) (q (q (ReplayFast.packedGroup 6 0x10f60038ae2885b001c56f4423800e2b7220fc007106d107600384e08833001c56a43d9800e290a1e8c007159d0f0e00384588757001c56543a1800e2b221cec007158d0e6e0038ac08687001c2f842f5800e1b8a132c007157907fe0038aba82cb001c0b241f5800e2ad20f9c0071565072e0038ab0827f001c775407b800e2ab203ac0071551018e0038a9c80bf001c543405d800e272a029c0070fad014600388d4809f001c467404d800e1ff2016c0070059012e0038074809337342858dc8803f40642814007803e001c28e807b0092012c1d089b8803f007c02684f7027e001a026cdf3003f001c027801f11da001c02f88f7220e013200fc051003e2364029884f0ece21a2029c05f000e441c029805111b2001c3b3804d0de207cc435405380be001c883801f009a1bc40f9885280a3001c027805100a601ec02f9107009a43b443e404d80f6001c026804900960e6c0d286f10c6a308c2b18c931856065c668405380f643b44ec4051800e013c00f88d9000e10ec3d6884f10a6180c810404f80ba013c03181fe803f014c132801f000e014476c805d00c618ac234401f84ca0d0c0268049272e09941a188d90396221c903801e83970bd434682af039607d441d41cb845a427c1ab81ca85eb21d44109319007a219c2ef85e710da108c42f426586862364003804d009208a42e6823506c6072c17a885d10420d5c6ad8c4d196209946b842f591b21a341a182290b9a08d40e59207003e0d5c157876f213e180c41a401f91b2007c4ec9055269a48f444041cb809e0134443883b10ea0abc3468ed1213e205c40a87530eba09a480981ca84d3182c134836d05e90d0e03d82b300a63f6203dc343000e017c02e872d06860564027804900960eac268816b25560d941b38deb073a01ec46c8007087640843048603114101ee46c887d11d601ec76588ed10263844834855f109d0e761ce834287570d0c281839d8a3a001a1a1c1590092012c1d08c19073a012c0248c1911b2001c21d804f0786127c1d5868b06861b942948819265a23921e1c04b009230640038523078613dc09fc6eb027d0f0e2918cb10d7a2d921d5c04b0092306446c80070876236c75887c107563b5446e43ab8a52001a1d0c00700be0174845439d800e017403184ed09de118a1a1c68b0ed107fe2c3846883e7013c02686350b25014e34c8052839720ec47b81e310e9014e026804b0395007e4ec885d03c62092003c053003e001c3c68503073a0124025801b0f461344282879f0952143c4538b991129018605781f2800f018400f800700a50186030801f0de1018637588d0800f001c3d1401f80a60d0c46c85210a32144c37686ef119623442ef8ecb10261bf440b87b10fa61f34301801f07561f6c3ce92f30c3a0f441488061247e07fc87483a11fa622420ffc291219a013402481ff108a159c9724061a19a01844238291003e0e86874923080c30a5c8668561009e0134025806100c6169c1d08f5b23ea0dc44458ca7026e197a1d5c5810afe3b2c40986fd219a22fc359884c8743433442386b3113d0d0e37783430dda229c450804f009a0e8434a857b0afe228c45288290efe3aa498a4343918a014c28c8513009e013437686ef07421a542be857b0b7e17342e5857f0b1e1aec46c805d00c20a941a183ab078620844198885104a3f1c3ea864e87873b4c40b87cd0f621dfc43688f1110a47d444181c3236d0eae47d88f310ea20ec2ee868d0526316a1a1c04f009a012c18d866f05620ae476984a3102e204c3d88e110dfa0d0c443883b1e2621621a1c1ff11be220c3f7885483ff1dfc866881e83c305fc5d940538686226402988d103c227ac46c41e191b222ac029834311322344027804d009607fc76086b90d2e1af46bc84a708da19bc704831b0d1a1a24435405380a6351445840539132014c0278049003622c4276935080a7226428487a30a12017c02780490096018c45888ab097e13bc0f08053111a12047af439d89de1e8a1a1c6ed073a1bac453804f009a23bc47e844506860e8447c8d631bae0ec42b188e31bc21ae40ff43a18d2a24521a1c8fd00ba018441e82a505260d0a1cec6ed11321bac026804b073a351434b81ff094e1af4236866f0636219432988b0873b0124027804b00a6017c03184bf03c2006c46584451bae12044554343809e01241a18d8883970cbc0e5439b809e01240258ad6869711cc366869710550d0e62384331b150a161fe85bc83b33be436b4077852601dc9379394836319fc37182c680ef1a441498f5d0ab63a742d6834280b317842258cf31e250006397807703b2449402c81b106ce0d2c142861118620d54000434b8e5e06c403b81d9224a01641b28367069630c41aa8ed312b6205c21f879b0e560ea46f58987269e1fb44ba434b8e5e0764892826300b107663978c3103620764304830d88764082142c355131109ae85e865883b31cbc0d88c310c123f940ec8a252041076639781b11862182482e807706aa0e6a0d8c3ef131501de3978951139a01dc89281a503620fbc3049010836310ec7f28bd080ef1cbc4a8807700b1064605793250ebe04362ff83fb087e10da02cc10d03620d541fa8963046a13b430480591e1a064498a88170f6207644ba826b12b63f9472f92a50876261c14890eb0b56187a135c43f1dc6) (ReplayFast.packedGroup 6 0x16c30b84610896160c36586bd0d760bb47d78ddd1f0e331c64191e30022375a02cc6ed075a0dec02d86170bee08ac27b84f1142e27c44bf8a93089601644978a3b0bfe0fec102403b8076277a1d6c67b1fa20dec01e897313be0ff4590420586ba081201dc44b1daa1ecc01d437b80b61dec33d86ed1fa202441bd803d0036002e2f085fd1e96112c005437b8cf63f441bac3fd00790d763d887950bc2105430f8095052240a2005c64b1262404429587bb0f2e05041f084af0352131c983800b0f51016e376805b0dd629aa195c075047d0c262818b6485e7095412b90c70146027c11b8561009601d440e4109991a441a004c35d0ee21dcc3938719012e002403c810918150b56158867f215e16bc1848e6884e328f466b850b17f9016e375805a84cf0cac0eb87be847f1a7c2e8405b8a1208ac278805b012108ae2fb8c9080b717dc3e8822b13b608e428486cb12b2016c0ba81811f3a0d44689896f0cca0ae484985a1273a269427083232472295202dc22b13b62564284805b0472058c11f8f9d06a225bc33282b9134a0c8c6888fa30d7a44d42708a54847f13dc01e83fd02b2131c76b87c1264e28c2115c22b12de0d542658a7c845705745c2803d007640e453e410186a6044a03dc69504e100f601e8a130dda006c0808a151402111439e403d820228542fe85df007a270403d8955219a0d6c33b880910021ec46fe8e3d132608ac486823f06be3a447668a0e8457040403d8955219a20046fe90351429066625a87d880f7285401e89c11f3e040450a803d138206644c9905b121a0a4c2ef85fd111202443738817102a206c3a9879b0f621e94381922f0efe01ec503868b08de0b5450090010d0a02bc223822b0e12099a16ac1a109060dea03dca15007a27040cc8993020217f404886e710263afc159867f0d3e0dd403d846d02b20b520ccca15007a27040cc868d05e2401494581590f8e024216ac2f30991066650a82f1007a498c4e04101875a04044868a150fea283c303868914261b8440986fd0332255401e89c10e863f4c5064199961a284a080c19902020b5450941018202255421089930ece2852210ca15007a416c4e04101820227042108a13007a2852210c19905ab1d3c50a4101a5162854080823f0332281c04883ad141e0b54409926d1d7e05648a282f387fe2802080c19913822854080874f1425066650881990dd6284c1798091084227040808a14884328443758a130d2e0f4c2368a15075a283c34487dd1c110bce3758a130cfe190450a82b3007a27020ccca1512aa28440cc89930ece0bca0ccca1120b606644e043ad942228540cc89c10c1e1c8c1fc84211e9a24343058587075228041d6903488431bac50985871326478c2ac8a0d0bc619d428a41998dd6284c01ec42110263b2c507843d1422066401e8a0c887b12ac210c3570dfa1edc7ad8955141a37dc2278a1085e71bac509403d910a178c01e89931e9a24320ccc67d0332283c34a86fe833306640488ecb1026384437e86eb208a284a0ccc19910263b2c50786950cfa1bfa0cccf8114261edc6fb895482034c64048c091020237cc53141018af22992048ca65012215e43768a6281230244532810113a61bac294409194ca1bc427b8a610122006a080c1010dd602265328089123e2984149860102021bb433d801b1fa2282497a85730fcd040653181990202267a0ccc2f103320acc044928083330664531875114c9066653181018b262992044c10114c20224376867b003629947e8809183362822044c10114c2298c2ef905b03320224504835b12d229943a18a5d133e1a3475188170f361ec404885bf145610fc395923f0c360ea42bf926714bd024682d899f0332298c1ad896914ca1a340808a611d46205c3d8874314ba022450482b31f3a177c36782f30b96282451587eb012210fc1c6861b2062297a179c3070c2628ac52f8581247d04060cc86cf0c221bac531835b12d23e742f68723053e22d47e5806302ee04020ccca6520b6267c11f819900361bb4531858514ba178c33a912c833306943e48c4b1032208c4b4873906420acc936887105ce05640b381710842066452782f304b206dc67a408994ca17d40448018808f10f402345798da214a44e98579011225a22bcc6d10af1164e368859312d215e61ad85788b271b44816859306ae02244e9459394ba1c1c7ad45858ea2164c4e983570b09164e3a187508b0b1acc7c28343246215fc1cc8a090bce161448f910b259e2984148829b18b60cb4346899e8113298c3a18a5d0112204c2bec6fd1fa515e62bc88011bfa022629490350f92274c76580888af3298c2bc8f5b14ba0d0c80189688af315f4531452994c61eb44b48579266614a44008a5d068615f682c8a088af30d5c5314529a6661b6a292c2ab06aa0352289c5130a5214b429287d883630d4c9464007800e06c2023c007008d006600380188acf001c37d4561800e1d8a12cc00704b1156e00387748aaf001c3d5420d800e0832293c0071a51148e00385968a1f001c68f44e1800e1952261c0071cd512c60038c98895b001c63244a7800e18ca22dc00708b5127e00385b68537001c14d409b800e026a247c007240112060038620811f001c0474469800e2bca22fc0070de9075600381d488bb001c2934459800e2ba222bc00715c9)) (q (ReplayFast.packedGroup 6 0x2a0c1db40df94062f1a02cc009003e043c2fb831d030600940fa8b8500ce0b740bf84f500b6185c1b490cf21c624cc5e340258012019c0ed85f7063a007c0bc8f9d030613d45c2805b0c2e0164012836904521dac86790e3074e037c4e3822d1221037e4df8bff067a277a012c059004a002403381db0bee0c7400f8183017605e47ce84f50abe2e1402d86170d96037c1b4866b08c224cc03a89c281bf1a5c34a80de80b3007c004806705b6076c33f86cb00b211d434b82c680cf17dc004831d003e060c05d817902fe13d42af86cb04ba0954033823b07ae03dc03a8beb09fa26e207bc009003e043c36585f702220c740c18255023a021c0bf8b8509ea016c30b80bb00ce09742b0823b243605e42af8369219e04bc1e08129074e140c07b41298cfe3e14094838e825f13f4097412987923bbc99184890ec1047633286630b9e443205dc2372449016605d805881bf00f44ef85e10d92047406f89a8823b2a5c5458aa3050a24e206fc0910d9217841fe8a79124a17ec2c086b480f74bd43f48ebf00f502ee00485f7063a007c0bc8f9d0abe2e1402d874f0112112c2fe809107fa3d2c10489d125e20d7448e40898e9e17f404886c314a1007e0048b85007a016c00485f7063a13d400f819b003501de00d85390bfa1784225809107fa08243ca87b10e6e4c1c97a822920dd007e02d8009003e21c42fb831d09ea00ee2af803a803f016c00485f7063a13d42af801f03b6074416c80770176022406f803b803600ec04840f5804a008404f81f481bf016c2fe85f700120c7427a855f0d96173c236807508ea11dc04f81f50522006c97a87e91d7e3c6c04840bb847249b40b38556811300245c2803c80f7024478f8a5880ef17dc004831d09ea007c0ed82d90abe2e1402d86170d96118403b8091007a178482685cf08da37e44e18dfb012a0da4137902880ef185c499874f0896006a00fc5f700120c7427a855f0d96394415b82b10d7a0cdc00f823504ae097414d809f030205ec17a807709fa050c07a40778776140c736401f80120cdc2fb8e51056a0ac415b8079063a13d45c2805b0c2e0da40fb801f00ee01ec3d382f280f71b2c176807a80ef00245c2805b00b2112c01e40598bee0024102831c803f00247a88e5100f217dc332855f0cfe016c30b86cb003e433c74b805300ce016200fc0091ca20ac415b833702523d4415a807903ee0da42fb86bb0d7a084c3378665063a13d45c2867f00b6185c6ab825504ae431c2bb8561195601ec044844b003e185c4fb828f126a01dc54f40898c2e1d3c5118911051e01dc4e3407b98fe32ec6d68d5d03ce353a03cc00903ae01e419a82e480f300245c285f7063a13d403981d704ce157c33f8179030605fc087825d2436095443c82350ac20894173910d06d21acc360866f074e0e3c2448227175d016625d818480730c043df40098bee00243e8401f887e280c225890b007228fa004c059003e00240bd8e048013007c0048059003208e40b186df00b6185c2fb86cb1a26097414890cf20ce0874089804b01be063c0c284f502b2059c33d807903a602242e085b12502254c03d8665023a1d3c2f080ba823b04742549315102a204c40c875d1d7e1c0409c8f0513622a3c495853112ed04e61ba84c6823b140c55540bb8bfa2e0c5139265102e15fc681408980c63f241bd407980b2058c02d8617003e1b2c68990670226433c11c85f704ba087402580df030a056400486df217a4a042e0846d0c2e4c544098ebf098a022200fc6ed00b2058c00f90f300b6185c11586dd20b63f6403c809f005a0604703866f0cca002436f8503214a4c5440b80bb1d6a03d444786ab1a322d9207ac12d137102ee02c85f70d960a441378389168a02ea03cc0591c0e19bc33290f320b6002400c823902c61b7c02d85f70d96344c84d825d0522087414e8e7904de2c5c2819315102e01e401280bb0a1e223c27083c507d2041a05dc7b100b617f402c80190e9e4bd400d40798dbe00b41c283891f0e2d142bf874f135a03d200fc0590d9617dc02d86df0032002482d8617045605640bd8d13003e140c0ba8c870035007e148826f07f2006c2fe9315102e204c40d87b11d7e1c0c97a84c712ae26541918aa48013016c30b80590dda08ac00481e1003208e436f85f70d96007c03c8fe125020d440b3817b1a26087413781dd0056102a03cc1e100b2006400f805b0c2e1bb411586cb217a0b64039806b043a11ac6898181126628f200fc05b0c2e1bb402c822b0012006411c86df0bee46dc12e818102f6060c703801f219e254c8718933059625ca00fc01904f224cc2308503179634d2004c05921da056482582b920b60bc40f0801902c61b7c19d805b0c2e17dc36886cb0cf61bb43e885c11bda05d40bd817908da344c14890cf20ce087470f90e301760774015847d08fe0e1c00f89331b7a34d46418c55180e04e403c8009012e0b2438b8da30e660c0c08e8cc6870f24f41c3801b098a1ee43d892f51442288c3c28910870f185c04441e180b2058c02d86170bee17bc0f085c120b60ae48768ded02ce074c0168063070e0dee1838c330c29078602c801906f6078401e437b8bde081627a801a83c325cc02c805b089617bc27a861700321b7c23085031b7a08146d182c903c2320a102c0590dbe17bc27a85030032) (ReplayFast.packedGroup 6 0x7ce22c92b702d6133c0f942db8a76180c39b42d583420c9c1bb4241a24e13ec15d82ca8043009c01083cf009903d607a8345062a090401642cf865202fa15dc66f057603f420e420f841e0d0205fd2730dde02fa166c0d30ade2fd205fc4ed09f63c1c89380bf171a1f0c72b42cb8d3e146a164c26722a617e405383c30176123a160d23708190af6190836f17f9085e34a857a839b085c0e642b78d7a2eca14cc0130df10a3e30b90ce85171654038806d0c26340429383bd03e200b2078c0f1010d0a2619482d4850b205c7514283881200b2103c15d06ae081a098c6250c5a0ba2082c131020909ae126818e84bb3dc406b84b3016d00e6367823f05660d4473980390382059c03a4253866e0444438422384461e42082c043006204120f3c69301f504fe120828905060a2a07ac2bb062d015e6c78dc306da3692001c23900ae0d440018f9d02fa0b0415c80d91fda3b6c0c0813f236e17cc12981532726392c8e7916b074e14d46f280f51aaa370c64281e71ac9094e09f91b70be6176c86391bb00ae43cc11c83510582000c04f802d1db6002415c8fed0cba3e74332866f085a036411284a10d8215fc88e838f07521bc40d58523012e25b483f88130dfa29dc4a486d2812f025c53242258a66437209fc0571f3a08e41a882b902fe000c12981810cba199409f806f02aa06ac85e86c10b32324209fc23900ae0d4415c8f9d02fe000c32e86650cde03640d785330d820974110813f03c105fe0a98b2c80af05cc001c00304724b040bf8056829b144c37840578d7a1bc42998b648007000c367912904aa0b6402b823906a205d414285cf183e1c6c208803c82271d34792400384724b0414280030fb20a3a001c0031f3a05c44384003800605340894003847209548948bdf25820a64289800312e6096c2ed817f074239ec0d681ab031a149c0ac897112921b4c76788011d6225ea001c2392252307c96082990a260a140b181ab044a09545c9851302e209ac6cb8c01000635ea14cc23925820a3e0bf86f0850b08e460f92c100ae14d445d42278d2a392202bcb65047244a412a86cf05b20d4402b85412156063a02bc2392252095416c83512582307c0bf8057044d09ae64282c91b49097611086cf07a609aa089c1630225083e05f8e9b031d000e107836d18fa36fc0018dba8457135427c422782d613e2112c1130319053e0a7923a842717ac21540498092348a104c3cb257907d610488171d9607d454642098fa61e7453b420587ee12020facf83057907862c18b870b3e12020edd0490f7600f478d85e70c86192480e41c7899a0132001c0031b6d02f605e903280f71b3403d40258d9a009209ec61107c5000e09e80028277182409d41998dde06620bfc6cf1a25057e2ef874082870f6400c40db81b62e8a09dc603120904be0b3802c825306145fd818e823b17ac213410f9a1639ea07bce9b0aa63fb207accb70aba32a46628ccd195e09546ab8619072a260c166817d18c503ae8578e9b047e3a0a074c05302e6095206fc225027d02f63df869901790336123841f241503261f890ba814b0a6c11a85f9183e095c05281d70095025e0198a74812b0f4c2e8836480f711cc897849b094501e634b936280ef0a7c11a92c880b30fbc1fa403380ce00cc4ef897306b2178c155867902ba3ed2019c019007a00cc4ef897300b20ae433c84c1001229fc82987fa80b300f401989df00b225cc4d482a9001229fc2f283fd11ae19e41ad832315a64d1c4048807100220343ca87571dae1c0c167916f0112070c0e3841708260f7c064807714fa1864949837c80ef025411c803b8bda0972019c05912e619e401d85470066200403b8009201628a203bc033100225cc2a280788067016401d854912e607142a380330a8a3b5c50a83fd11ae019c1ac807719de3c6c404815f02c211c43ca86f70826105c38b80c9012d00ee50a803b1dae01ec11782310b7616b44b982ab0cf2151446b88d300ce0d6403b8809100e1f343ab855105a60b3c1c9813b002a022607580e90991005600a91ca80f700f42f289731126019a01dc9730a8a200401d807980ce01de1ac8704807700ec1ac86da80cf002453f405980b2285202dd1830f51016602c8973001229fc2ee867925ae20243d8923f146901664b98679007a17940048a7f06b61b5440487cd23ea070c1ad86d5100229f401e84c1053246ec14f8e0502b2113201dc0091451002e1fe800a804b11cc9638006803f030c07d84930a7900260048b85007a009402d85f700120c7427a902d00b2007c0bc8f9d0075016602d85fd0d8a178401285f700120c7400f8183017613d42af86cb0122006c1fe844b1e9608243d8861f05221dac07a8229257e0cac52840258bee002418e801f030613d42af8b8500b61b2c012823520520974148803d00b201dc30b8933012229bc51a83fd0bfe0d7403d87b90d2e3c6c236866a80b300242fb831d003e00940c1823504ba076c53a80090bee0c7400f8183004a08d412e81db00b62e1427a8a030abe40a401e85e105221b2c2fe80890c3e1a5c3f487e70cd63afc6fe846d1c7a3c6c4d940258bee002418e801f030602ec0bc8f9d021e05fc088807909ea2e1402d861700ce076c16e80250ac200b40fa80590bfa0da486790e3019a024c1fc80df0a7217745e3890b0e16)))) (q (q (ReplayFast.packedGroup 6 0x173c28d847909b6212402887ff06ce43241e580090d7a005c10f86f1029a007c36685cf09b61a9435883cf21561aec01880010a3611e44248051066601543ff8165009a14d41fb86b704c62e4a026c0090d7a005c10f86f1029a007c36685cf09b61a9435883cf21561aec01880010a362124028833300aa1ffc1b390c90fb20fac5c3804c80ab012c2408c6f0fb101461b28db0803f005c35286b1003e014402a86cd06a642aa02ac0090de214840c44051803e1a9435d8e7709c6139433780c90b9606dc2bb8de903a60136004821f0062000436686a50d7a013433680090d1e0c7c52c8a5712ce2744401899c809b0024177868f14b2295c528849914a5010e004814c8063116400fc009029a005e004801f0c6218a400b86ef0d9a1ac435e90930062013400080430d621af437786290c6200c484986cd06b2014417f842300aa101c2974055a1264d12029c3bb00f5014636686b10d7a173c16584d5094d013615c837f22420d3423c808e8063424c36682fb060a0b2c25384d309aa133417481ff0ce1007e0048017009a1b3435d8ccb19b644440008031003e0f6c1b3401f8d621bbc36686a5003e1d94021cbcd093636ca00fc3330d9a007c3d0854305fe1902018c0090dde005c02686bb1996444400083330062054466740318dde1af40188041991e006a018c6b10d9a135426883051b65005e02686ef0d7a1aec00b803102d6332c1a79283072900c69c98f9b0c521a1c0298149006210b426780508063101c26b84dd09be1a6c2534017809a1b3435286b10d7a1aec0208353079e0f1c00480012726005c02992fb1799005e004847b004e00049c9861719b6005c273805506c636b46da8daf196a31e41ee80cf0422317c0218031210615148b88d4b09de0e9a02ac6cd07b5010602686bb0436002402a80012726013436686a50d621af435d83631b5a36d46d783dd00e635c4067821100820b0c2e7851b0d0632d40218137072a185c3078a051e12356c6d5856311821622020c0231b6a35c41088dad019e36bc1ee93930672185c2f6839504ae073c30780b302fe01f4724840500821d5463c8b25040101ce004836300021af46d7804d1b5a01549c983390d9a3e6c31486310986014c0a482e918f2345465a841f01ce142c31c910f1e5e36a202ac073046e0152039c009009a1aec6658f9b02924e4c02980010d9a1a9435883cf00e60d8c5e640738bae171c1378bcc80ab1b3416185cf08f21582026c0090c5e189c039804d060e0002026c6ef0d7a021465f84a70d621a9405586cd0d0618bc313807305d201340778365196a01542e784cd09aa027202ac3650d9a06fc16180e101fa01546728197189903be3778085197e1ac435280ab0d9a1a0c317862700e60ba4259824504860da40b6802d08f2173c1a48bcc810b02ac19c862f0d9a189c03982e9009a1bbc3588641037e03cc077808506220c1c1618365189a03f407c871281e703cc23140ef997e0ce4077846281e700242398fe3000103be0df84731fc6038616180f301fa0612055c04d0c761b3435286b10d7a1aec198805f01ba02ac320807b08e60bf47ac8e330ab22d6412a40ab8012013402f80e101ae0374199833108b61bbc36686b10d7a129c055837f0a7a000400486ef0d9a17240948c3c815711ec26a930e80e7013437786cd0d621af420184070812118c07083390846173c16584d3094d013635886a50dde1af41f2807b0a0a002435886a50de21b341f5855900e61aec02682d9193a2d6495b8237000217642698dc2809b1b3431786270c76013431d8254809b021412b8237218e0eac0bd804c813b060c0c5809d00121bbc0a6409d8012060c0c5814d175e061405581351776002404e814501de39c485780eb1d06125423a8473214e40ac19792710b0e13e410a862d0c4a03d20c1d0a501f504d607d8baf1d3604d20bec0090472000c29086f102a24b0207fc69d056240cc85792411cdd032e82b90af206500fe197803f206503261c6847b050500fe81581d1065e1a64158867f0196060c45a803f0d8207e4857831a807f032c0c1832f2056216c19681d10d3217b43c986b90192333c314803f0d9a107c123403f801200fc27c85c30ba1032e197902b065a07440eb85ed056203fc5c184bf03d6161c8578699227e0c6c2b882150502032a07fc32f10b60cb434c85ed056219fc36084a70b4618dc2ad913b02fa44fc814836681e3062c0c780ff01e10d663148631091507be0f789f2868b2ebc6528f7f17b108261b2836722ba47ec0f7831b0d76017c0e982088683074443d415f82be182425a84fb09da39dc0ac8419004e02fc12091e708e64ce434f849d094204540908345068239f21a2c537033e0ee4373415f8dde00243668473017e3c1c167925709f613b473b82bb00024ce40ac82410ce60cf420c802723ce1a7c415927302be048436a8ecd100238e41a28f911716257a1a2c9d906831ab408f433d801228ca002c0090d2e1bc42398fdf080645342f58173035e4374725928f085e051c00284a30677380c360432782ce385a181c303029212f218ec68d209d0c5e197904d1f3a05e40b88d68862b279404842bd97fa342415e83731ae1096e3c0825a85eb134c22f42758bae172c2048407258a108c13a847b058d0bce2e78e6885cf0abc0f186071c55) (q (ReplayFast.packedGroup 6 0x58c03086cf0d76488c2e786bd01ce41941b88010832b3e7410192231ea105f6367867f04a6416c25e82b3064e3f3413c82731c8e0964099c5071831028615983271f9a3e740b182530d9e02840be817110f609ec17981d10aae0332082c3350446071a073c35b194634146348d411a7221dc073821107c23cbc39481050d4e1e0c2c540c7818e33746828caf06de04cc6b681950d761af49708c451b2236346a3827f07c2222c6ac41c797820dbc914419b86b625cc029801900c2076c04840a185664a0482681711f390186050806106b625ca050cf9f00a501860298f9f00a611640b5842d099e09941d086cf06b638141ed803d0036066c4b740538e5e0d5c02989df01224c7c01e87f10686204c2be89d680a7014c2f686cd0e5e0d5c4ef8df7038e029c95384ef1fca4304050890708aa12c467f8feb074627242c3866703fa263c1b5820f00c1071e678803d1fe227220d3c6cd065a0a22029c72f0cfe069c0218245000e014c42d83d10736125c1968724834f1b343978043048a001c42d83d1073614840d3836706ca0ac4333902b0d320c6c26d82810496062a0d3d29d1b3d06160b580ce82a3063c2b68184822730649108c7b1a7d04261ab8f4f0c1a07643b687bb119900563f98377045e069c00a40f18c76042415e40c19d7e1bf463940119b0e32bc6c6801118e1025633b86751299020600386c080a7090405f404d8bda0acc193816304723e74367867f209a0dfc81581770aae482c12d4025828609ec76d40218cfa166439f401f8552497a00bc03f0489001e01586bd0d621a9400b801f000e129c0268641031e062415a80a302ca014c2564007802e0084015801f0d9a1a9435d82f5099a13bc16b85c90252028c04f84ad000e207412285ed010e020412b40218056007c00b86a50d7a00848f38025094d008635e80170056007c19786cd0d4a1ac435d82f5004202543208473020e423a04ac2450d9a0bd41ed83690d06025416b84e902f609546b38ca4812b13545d740878c520922040c5cd0492332a026c6cd06a6021c23984a68057013435e80170e3a0cd419b802b0a3a0eac87a81d1218e394491184e48057005c35d804d0d7a1ac4352801f065e1c7436682cf0d060cd4119809501e2429404f8113005611e404082d70181044e11980950e3a0b3c366800709b60b02078c6cd251203c2026c6bd0d4a005c00f832f0e3a0b3c37783350d9a01341528e9701c608cc04a8fcd01e1013600b86bd0d621a9400f832f0e3a1b341678683009a09f413d92aa809b013400b86bd0d4a007c38e82cf02a2044c29b4151865e02547e686cd01e20e7412440958d9a0d940e5809482271af438e851d0755013600b829d0d621a9419786cd059e1a0c35e801f0e3a1bbc01580231c8e001c0e6827304ee0134124818b09b63292026c4d909be26e200fc1130d4a005c00f845f0806075490b84df09b211ec239840905ea1b3419b832f0d6212f40a88f091bd20a2c22c83610099054629a83350d7a1aec1024113802e007c19b86bb1dfa32fc66d8244803f005c00f8113066e054477e81d104a9044e00b801f02260cdc19a90f50a420d0427241138d621a9400b833700561b340118007065e12f429684d5099a1d94879836518a5007e00b83370d9a1a9400f852d02a23bf43b2817504aa0e5c0e382d6803f005c19b86a5003e14841d5401f8d9a054477e825505ba007c16b40098012044a115c009045507d600481f480f3002403c4129801204a202cc00900b10006004800085b3002465842cb80122f42161c00918610a0e00492e884eb0024402426f80124b8a131c009143d097e0048f66848f0024794424580121bc2121c0091535086600488e8841b00244734209801221ca100c00910dd07fe004899083f300244da41eb801226ba0e9c0091259073e00489008383002449441bf801223820ddc009139906de0048a36831b00244b1418380122a420bfc00913d105b6004895082d300244f7415380122a620a7c0091245053600489b6828b00244c041378012240a09ac009133103f600489f481f3002454240f580122922079c009123103be0048a3881d300244a040e1801225d206ec00912f903660048986819f002427c40c980122a52059c009126d02ae0048a44813b00244c2409380122a22047c00913f1021600489a680fb0024539407b801229ea039c00914ed01b60048a5680bf00244b8405580122772026c0b918a500c605a8c18803f11e423d856102ca03241d5802d013e061c04985210ec9005e00486b10d4a1b340d88017029a1bc400f80310d7a0134893818d0312036429081530a6a150c10684e309ca47bc20c866f0b8a175c0e0820904ae08648e782751d2d01360048017029a1bc400f803100021b34358804d00da4e4c120866d00aa017c26d8f65060a4d1202fc06d083247ec3a240558a4210648fd83671b65013600f80e90012053c00b814d031e002400b86f10062000436686bd009a173c26d87d901ba017c1b28db2809b002435e803100021b3433786b10d761a941e78107214a05a4026842318724d12026c9bb0146017a00fc0090062005c36686a50d621aec10f801f079e1bc40a68169009a06ec16c8c5d05be108c1d585f306660e64290825f2536012a026c009003e005c0a686a50d9a1ac401880010d76) (ReplayFast.packedGroup 6 0x13b490690af0a6e0c2c82b80cb031e000404680db035502366be8d1b06e63662045d0af09da10640118027024e04b49068069029214dc05a808b23f609ac901408b995a0b8a038c0c10121018e09581750135015e0e392e4808b023467f808b04f900ee1df8fbc806b314c5d7823f006a088c0f6820501a62eec05b813f257500d606981af00e208fc3548e4b0076089401a80d31c96089488082cd0cae01140ea8f6d01c614fc07c4045819e373a01ad101059a499489f865720e20aec0ed90311b9e00d420d80ce806b076c95d808b006a0844174403b81a6089429a8f711c9608fc10a865704a602da018c535198d0026115823902ce05ac050803b00120a240bd80450a0600c2022c6cf008a1a8c0928fb7090e1abc1da404584720024144817b054200ec0b5822b00ae087c28180450199015e0b38009054200ec76d81730aae058c3678057020e090485e4057801205ac1158239051205ec7f09221004101166d283731b1d00862818056801300ec11c80a102d6058c11586cf05b2071c11181830406050c14f804500c605cc083928100120484010804b242e1fac1fb41078cba041a0b9c22b0309018e2878fb6808b00ec0b580448013080c14f8143038e00ec0b5822b0d9e3f8494085cf0602018c1408ce3049a0022022c2030286071c70f822b019e140c60c403b8472028411581d90d5205c47b181731c9608940e382230b4200ec93292810042011213bc1c700ee096c1458e7a811b023467f40299eda102c014838904ed0b1e0b5836682ef141465240c3a14a05dc0614185830a129a127c24f0ce10b0e0b581d91c0a07cc12c42c182d619120a8c0a702a10afe42d819a83e3077c122412f8d9e1a5433f83cf05660b1c3098d0124220e2c0f8812e85770e0c8cd833a856f0ec42428e98854b037419181f880534bac01440f181e200a2010c02100510a8e1e68028823b047401440a1814200a201fc03f0051086e10d80288087185c0214131826200a2109c213005100ee01d802880f3185c03c42a1a37600a203bc07700510a7e391802885331afc014410b8c2e042a145c5e900510396072802881b7185c06d4289a58200a2143cccb00510a0631c802884ff1984014427d8bb200a213dc45b005109e66fb802884ef163401442738e1a00a2136c57500510996234802884bb22d4014425b850e00a212cc4b300510956953802884a70f6c01442519e9a00a2124c559005109167ac802884873c3401442418b3200a211fc617048908ce2c8802884571bbc01442238c6e00a210ac635005108463188028840b18b401442038c5200a20fec627005107b6312802883b7184401441d98bda00a20eac5eb005107462d28028839b168c01441cb8c2e0a920e3c29f005106ae31d802883070a84014414d88aa00a207cc63d005100760c1814d01f2051400e8242824b1abc0924025804a00620cdc4f30591065e1aa8cde8197032c392413d80220b0a095c2bb0135047e00887f6820f19bc083407b9ce2047a014ca7d00f600a40088c4f146100a6014809107420912015d0610eb209b2014c13d14aa00ac1788365027a046c0218029094a32f2014c04300560bc41b28cbd0086091404886cd027a00ac178807b117a04ac09692db09d6139c03880290cb20e7c2e289db14fa2dec3988516827b024401582f1027900ae03d802b01222694194896f002229f43d689db091a19f45388f5b100237f4328402b8122269453e8a55048a00ac95c807b00223b9440986fd1eb629c44ed87ef252a25ba07fc32f01fd06561aa8f9282fb04540cb84a308da1ed209ec0bf0489044e1ea8298820b3fac6738e3281cf0d5448340df8356037a071cb090861034682f82e1064a0b4200ac323002a007a066c5031a7d031e00880c12632204c9a940878022030459f40758cfa02042cc824480c3179c59b4053901a206c70a404d8f7a2034639403984721b3c11f803903a201d2008c011009a0912012c2b31f9a0094940404d810e0184029804d00a6021c159801100c21b3c063906b200a230c2f683db053e3f2c06840c780a6498c043c01100c2014c11c80a1010e089472581af0a06051c001829f0c6e38149328173250200ec0108250810f004403080c70d7a021c14f8308810f031c35786a30d7a014c11c80a10032058c00880610d9e38140b380cd241e4a04163822b031e021c287848703da01d2043c6bd0a022d949058086819b014c06386bd02c6004403082b918723a3c2818344818f014c00c801100c2031c06784a6818f014c03080110a061b3c34b80c7019a0a7c0718fd91c0e138432e83030611038e14f88b50d9e0f6c28185ed047205ec66e834701a204f412e8c2d0035034603185cf061103360b182390d9e381494081670cba19bc15f907d020e2d1401683890261031e02980610022006428182390142416c8258e051f4e033c69f81131db902861518f168023014c0cd82b3064e011c3a18f9d02c608e403086ef04a61424367851301420414008926b0d32199c197904d205605dc38d863f0aae049c832831b042a031c6b382a5019a038c2b592710a0e0adc62c8c09082203446ed40c7865e322418b40118336014c03086ef0a2602847ce82530cfe1424367835b20b612f40be801110e22f040bb8371018d004602982b3064e06542ab81c31f3a))) (q (q (ReplayFast.packedGroup 6 0x4bcc22487cd0bfa1b1433c8b1b0a9a152c0e2840f07264afc040817f262e05a2040c4cb1f2208c410c815b0de501f60b684cb01b901ee2bf80a71d2a13cc0e18429072215542a7806280f3007c01c806b052208d42ed85e10bba00f474a84f300f6018c03c855503c101ee1108fe51cbe43042aa809a80f3007c01c806b052208d474a80a700c6141c33e8555085210bc0d98f710132082a035c57f0bfa1b9c40d87031026384440b87b109fe16a41bc85ad0bc210ec0cf81a5007a3f9403584f30a0e1ae429b406b828a1fcc07e405d80b2011c34c801f029e0a4c98a8ea9003e0d9c2bf84ff0b52176c2f085dd087600f47f2823f00c6424433e859f0b06174c2e580990a0e12040f34059808e15fc01c801f0bfa1b9c40b87530f62017402c8293242a16b4800813c80bb00e4023857f047e007c2fe80010dce205c3d8805d007a1f7c09e405d8afe029c27992a1254a141c10e8291053a16a402e843b0852037c29b4047803e00e4023800100f2038403580dc80f300e4023801f00020d540bf816900d717f437388131d7e3a3409e405981ce073a023c039003e017c0239315102638443f08054808f007c02c825f008e0a1202cd0c9029d011e039814f00da007c01c805f008e0162031c0c90996023a02cc01f04be3a8c4098ebf00b205a474681ba80b3132c0484047808e3f9421d805501b643ac19e40478f3600f401dc33d01ae1caa01cc03b0072011c01c803b065a0ac433f801f0bfa1b9c40b87b1065e3e3403c857f00b2148c11f81ad057e0af41318a4a80b300e401d801f214e077c33f832f00f215fc9a68072807300ec33f801f0bfa00e41b380630dce205c3d8832f10b601e42bf806b00b200f2035c32923fe08d419685f903363b64052804f0a0619a43384063803e032c01d803905621a6419780ff1f1a0c6c0ef81f500e616042b48093076202aa01cc2b11f3a3e7c82d8327209a47f401c817902e2032c0994047927e413201dc04700d61604039801f00fa018c03d8365047e01ac023857f262a205c3cd867f00861a540408079066a020c04485350902148462b803b051d02260c581891d36030a041c335007a1acc0b78bc31f4a0e940418089224607dc10b4089892202da041c335096a1a543be8aab132e0efc04f848125c1020603d83650a0e373a03ec0470afe19fc11f80230a32020203dc04700d616042bf80731f9a0da40978f9c80c7009402a808500c60574023806b0b0215fc00f93151026384433f815701060c4c0368229029e01cc34b80791db200ec19b829a80c702442fc80a70176018a035c0470afe1acc03e40639fca13bc1d5851d047d011e00f9315102e1ec402382910526018c0358343259e00f43ef80f280d702cc952803d0fbe02aa031c01f262a205c3d88047010a0a4c14888131c221774979843b00c600f47f280251db24a94114890703a605740414063803e4c5440b87b100b31f7c19e4047803e17f427f85a90b5a17842ee843b007a0d0c7f28025011e268c064815d1c6d009e2fc8150803f08fc0338011003e011c4ef802708ae28d40f48090804f007c0338011008e277c02185df007a0f9c04886cd00f6008c0138007146a146428e863f087e01ac1ce8bc7147a093c64a40478742011c3a18091007a29d4175867514b21a5c2b3401f803e277c4b980670bbe007c02c8677219a40dc15587b71f6a20043ad87cf02b2057471c80910fe616d400f8059047e019c044807b004e025c0318a5920c213b403d8925146a29644d48a751a6e1fe453c4063847e19f403190f0812f433440387570cee070c169810301a502262768023219a201c3ab86771fca4304711843b08a6147c32d8bcf0746306c2bf8103253243c200fc23f00ce00442ef86cf003208e41d0803d01220ff436c88011dae007c15c869906a20564264846d1056025a00fc0670742024400c803d0022177c36c88090f2a2bfc4008ed7100e1d5c02182eb07fa25cc4d488d714b219dc1548779096a007c0d081a31b7e022462180d081b716cc2dd82ab06aa386a06bc3a9076237ac03940d380860622066ce1702b2119c8a2408d846a07640e3825703ae3f2c050850f011a07ec1b2825a811b19fc1368245046612b404640c187fe10d437483a902f902fe088833705c902e603d823e816f1a5c25a84a307521cac19e40818d2a020205ac1310d81026e1f98720811b1b041138c948117175411d8237065501ee27d802280c7008c27d806300d715fc01e8a3500ce29643ef843f07f615943f48a790dfa047c2c78a7480c715fc98a803d0bc2008c27d8063102e204c3d886fd0fbe13fc1489215023e43344898a2f259e2572031c03d00da0cf468387de804f1484011c06b0832009c01184ed23ce1b341d0807b1fda44ec0d3806308e63c1c115845d1cee0d2c339815904c6057c4ef89731f72019a03dc419074201ec00080070c7d01ee1d084191b660d941b38699000e07ba035c06b24e601ac05f81210832009c276812b23ce4ce423986cd033219643f6807b051901ae03584190046022c05c89b9058e3292035c419004613b4045808d016a01ac06b853704561ae404d810b175d026e045841909da023401180b501ae14dc00386a303de3bcc0b583650579023604584ed1831022e045808d07420d9a046c419047a009c096808b06be) (ReplayFast.packedGroup 6 0x416440488010f2a3b5c51a850d1c62144409c8141188612bc4ef81a902c2016a016c00b00ce00cc4cd89cf148e467c01640338016019c00889df14ea215c01940238016019c0108091002209241c88023007a28d44d489df0016019c084803384aa2492016c2551235008e033801b0bce41644048795260628d2010c03f0016019c00880230cfa11cc0038365004200cc2778181007a00b40788bfe8067019c0088db080430d9400d81a5004a348400d81a500ce004427780210a2200f2011c01b034a001c033801100464c8c254803308b20142019c01b034a019c00884ef00c200f2011c6cd0d7200cc25e8147006e13bc01140378016085402040338016073411982410d720854239879900863dbc01184ef0239008e033801b007a144451a40218016019c4cd891b139e20e48cf896504f2291a00ac00b01160282007c00b044608542bf800f00ce008400a930b038602fc13980a304c90056005800f00ce024412080148043002c00780670122090401980158006081c4fd400f8016003c115801b0d421aec12086b90446085431f885b002a029c76c90e925fe095402782130baa20c47f580bd06d209c47f68175076600d200ac00b0456033c010400f801615fc1208233001e000c0638073001608ac00d82330afe0904350800f0006031c35d81d11d96205c40c87d30e721e740ef8015006e002c12d8023015206941b2819d022a07bc0ee90a500ed00de00d8ecb10321ce400180c7120e1e240ff8367034a0c6408a819d015e06ea00ac00b1d96205c3448603048207441118015032a073c04e893b007a029c0dc4015801615fc115801b1d96205c3e9879d03be206439c80230152069499a400f801608ac001801b008e083410c80c902a603740b486030d124d34765907f0cf20d541558037115a16e4323881310363c3c1c080ed0f0e1d5c70887030a9a0cfc03f8015001d011e02b80471d9641542d6881312f226344f6405792f61eb44ec40478d12180c0088fc120aa41d2021cfeb07461e6201fc00b0586000a01dc505228500e6652849f01f500c64b989df10722492017c5090a02373a00ec00b038e08d476c801d046a002c0e382c50512002c0e381db005e08d485292b504860c3c180800b03b2071c0ed823504ae39ec145810f1ead00be00583650545007600581db003a000a016d29f074a0e9c7f58e890f3100a628281771eca00d2012c3650d9a002c0ed808d0532090c85282768047076c02b401f80160b0a00ec1f3053d0066194803e8027078c157860b045a3b2c3b78817102a1d4c3ae82688013437c25f827b07da0472001c00b0456002c28180090032004c159800b0cca19740128239014207643678e05038e096412e82a100063db404f89b900520462009c00b0025006600582b90027002470b400b801600440e4801e8017002c009803d1fca08fc28e80228027002c01c80130002006400f8365262a206c38188131c2220543ae88170f621e6c2f0801d005a03a4100820903d604d40ff82d51dc61cac8508f91052a0ebc117815b015900b601680e1031a05b40c88ee3021a0be40e7829119d500b683086c702fd007605c800a8027002c1d0823e8017007c00c9315102a1d7440b87b10f3600e42fe801308fe002c0fc80dd04320834077868d1e86413c363811702d2009401e819108823b8c3ef872b052a044a005c013003e006498a88150eba205c3cd85fd003a00940168697007a002c042801b067a0a0c346904f096a030200ec01f262a204c70880468027007c00c93151026384440a875d007200bc009801d006203a40ab816c8063418488b81fe803b038488b817e8027007c283803900324c5440a875d005e205c3d8879b0bfa058c012812d007a02c400e80e103d606fc0db8f4306460aa4346819108823b8c3ef872b05ee0a541ea8013022e1be200ec00b07fa4c5440a87a50eba205c3e9879b0bfa1b14345846f018a0334153801d16e602148309043031a0adc06c401d8eba007401d8451031a03a421f810d023600c4212403b9346418404e402f83f209d418e80dc805b00e402f4019803201740318169007203741aa801f00764c5440d8703102e1e6c4098e111f221fcc2dd80ef047e00b41bc829706ee0c9419084b50a12056c11785ad05aa083410c88190e721ec423f82f10bfa010c032803d014e016497984351a4a0f540178fef1809019625a85090d3e11fc178843f0fbe1cac2bf8d2507521c248808fef1b8e128c6b0812302422db2016c193005a043401e4063817200ea02ec01f0bfa1b9c4098e110032011e01c804680b300f421d8447088610a42328e0d1d0204140ce8433180500b625a815909e6029c2fc869f003e17f40cf8193030e10dc21c8e8308760ea48488b9125be1f2c200810106a600b421181b100de01a43f181ef039606f2023c055222e017a00cc03920b6006401e814f03220cf201dc039003e00ec15c905b256e006470b803d02b2011c0c880ef018a01b2023c1c1018a074a01dc23f003e00e4023805900d60a5414b829100ba15fc2fe86e710361c0c40b87b10f36204c34c807925e610ec0318fe5007a1f7c01d81b680c71ec42bf92f3087608d41308e110fa61f34178807b007a112403e82d50102018c39a806500e64a1c9a686f90e1e07940da82ad05b60cfc0b440818f62)) (q (ReplayFast.packedGroup 5 0xd9400280010cfe000c34b86c110b612a4747800d0026004400480508027006c277803d002200740cf8060801b00241b285031b9e00d498d817519490026000867f00060ca4197800f001a1cfa002c00b0002000c34b800908e60ca422f8365002607547ef84ef25a20014053820f2555004e005803d00360064001800900021a5c19483650cfe146c15a8007011a09bc37388190e0203c4810932701ca0b2c09a80f3048a004c07a40098002000c007800924e2003625c84b7002a099c025400980160064000800300aa0214046814f00260032000c0010022002c00480170002006400f8215048208cc04a89d91caa3f9401e401f8002005c4a280190ece04ec37388130dfa400a004c0090121005e0008019000600447078053266605644078801211a4164409803d1fbe01c2000c00900aa000400b801900aa002400093330eee000c12380d5003e008c00d8019000606940104023848e035401281ce8043065c0128136803f006c1528f46800300041aa80dc802f002c02a80090036006400b800f01ba14940e9825102a6180c186821a802f006c0d280030032015400b81591fbe0cf401e801b00324ccc3e08e2e802f005c76988131c223e4402f4017801638b40c680f305560944669860301e9002600c808700320154265835500bd000e00f8003007a00640089059100237f4772801f0032021c00f8009000600f40089059100237f400c800b206a3b2c3e48927002e2a0200fc06d000600f400483150031000e00582550005005e12889aa8007002c0048501000607541b38bbb002e07f4022814d00721aa455f803502ea373a00bc00b0012003c00b82871db1005e00580090a02000c1b38bbb03aa006c10183d70072168401781750069000e0018009802e00f4160800b002e00f401d801f080613bc004814b02aa2e0c23c864502ca00a413f8366803f002c20184ef000e1b3432d866308f2440403a80b5042a47cc5df4017803e005c00c801120b220046fe93332662274200bc06d00423e7c010801700321a2c0039331102e20543a9875d00161b3402a8085055e216c31f841f04a6053c06a82e7001b00340f880728043006499888150eba008402f9061010900860058019003e4cc440b879b0036015402f8525029e094403987e5067900766d88db309a22f3200cc067007e00644b9801d00610066005803f13be00840338019040e0242010c067003600844d48a59004600ac4b940238036008452c89a900ce00440118091009a081c39d89df266e4102011c02114b226a408d806700223e7c1b287251969008601f806700360084048847f0022008c016803d0bce) (ReplayFast.packedGroup 2 0x2c115803f0016001c0048365000219fc00186970032006c009857f03da085400786b904661b34239845f016a08a40028e1901d603dc17280490496009c094400580061a5c000867f0a360a9c00c800513b2004499e8052800f00241b2800100061a5c35e8007066a140c5dd82ed094211dc00640138012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26308 : (runProg 6 (evenMask 217) (s26308,get4 s26308 0) p26308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h94 h96 h103 h106 h124 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R (R Z5653 u42 42) u103 103) u106 106),Z970,Z970⟩,⟨(R u117 Z1903 117),(R (R Z6844 u46 46) u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z202 65),Z4400,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1173,Z5791,Z1173,Z1173⟩,⟨Z2198,(R Z7155 u47 47),Z2198,Z2198⟩,(R u121 Z2977 121)⟩,⟨⟨Z436,Z5206,Z436,Z436⟩,⟨Z1372,Z6150,Z1372,Z1372⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7425 u31 31),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3337⟩,⟨⟨(R u78 Z693 78),Z5401,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1674 1),Z6442,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2667,(R Z7655 u31 31),Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4196,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z5697 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,Z6921,Z1963,Z1963⟩,(R Z2884 u64 64)⟩,⟨⟨(R u78 Z263 78),(R Z4536 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1221 86),(R Z5849 u127 127),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2238,Z7197,Z2238,Z2238⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z529,(R (R Z5270 u42 42) u106 106),Z529,Z529⟩,⟨Z1394,(R Z6222 u47 47),Z1394,Z1394⟩,⟨(R u128 Z2490 128),(R (R Z7457 u31 31) u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3384⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5466 u42 42) u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1761,Z6526,Z1761,Z1761⟩,⟨(R u124 Z2707 124),(R (R Z7702 u31 31) u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4258,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5736 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2034,Z6964,Z2034,Z2034⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4569 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z6006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z7269 u47 47),Z2295,Z2295⟩,(R u124 Z3102 124)⟩,⟨⟨(R u4 Z564 4),Z5325,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u31 31),Z6294,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7484 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩,⟨⟨Z859,(R (R Z5522 u42 42) u106 106),Z859,Z859⟩,⟨Z1805,Z6606,Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R (R Z7760 u47 47) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4329 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R Z5764 u42 42) u106 106),Z1129,Z1129⟩,⟨(R Z2077 u103 103),Z7048,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z378 68),Z4613,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,Z6074,Z1330,Z1330⟩,⟨Z2342,(R Z7333 u94 94),Z2342,Z2342⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z619,(R Z5368 u103 103),Z619,Z619⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6366 u31 31),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2613,Z7618,Z2613,Z2613⟩,Z3581⟩,⟨⟨Z926,Z5551,Z926,Z926⟩,⟨(R u4 Z1838 4),(R (R Z6690 u46 46) u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),(R Z7840 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z5664 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R (R Z6878 u46 46) u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4473 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5805,Z1178,Z1178⟩,⟨Z2220,Z7177,Z2220,Z2220⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z464 u42 42),Z5233,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1377,Z6170,Z1377,Z1377⟩,⟨Z2454,(R Z7435 u31 31),Z2454,Z2454⟩,Z3352⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5413,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1698 65),Z6462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u60 60),(R Z7670 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4212 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5707 u127 127),Z1023,Z1023⟩,⟨Z1972,(R Z6929 u47 47),Z1972,Z1972⟩,(R u128 Z2894 128)⟩,⟨⟨Z281,(R (R Z4553 u42 42) u106 106),Z281,Z281⟩,⟨(R u57 Z1239 57),Z5958,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z7211 u46 46),Z2242,Z2242⟩,(R u124 Z3087 124)⟩,⟨⟨Z543,Z5283,Z543,Z543⟩,⟨(R Z1418 u60 60),Z6238,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u128 Z2494 128),(R Z7464 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3417⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1765,(R Z6546 u94 94),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z7733 u31 31) u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4273 u42 42) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5745 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2042,(R Z6983 u31 31),Z2042,Z2042⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4574 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z6022,Z1300,Z1300⟩,⟨(R Z2320 u46 46),(R Z7284 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z580 68),Z5332,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1490,(R Z6310 u94 94),Z1490,Z1490⟩,⟨Z2576,Z7516,Z2576,Z2576⟩,Z3500⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5532 u42 42) u103 103) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1816 u103 103),Z6622,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),(R (R Z7784 u31 31) u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4344,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),(R (R Z5769 u42 42) u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2081 u103 103),(R Z7078 u46 46),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),Z4643,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z6094,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,(R Z7364 u31 31),Z2347,Z2347⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u78 Z634 78),(R (R Z5374 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6386 u46 46),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2639,(R Z7634 u31 31),Z2639,Z2639⟩,Z3593⟩,⟨⟨Z941,Z5557,Z941,Z941⟩,⟨(R u68 Z1854 68),Z6725,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2780 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R Z5668 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6905,Z1937,Z1937⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z219 65),Z4492,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5821,Z1182,Z1182⟩,⟨Z2226,(R Z7185 u47 47),Z2226,Z2226⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z478 78),(R Z5257 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1386,Z6190,Z1386,Z1386⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7441 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3359⟩,⟨⟨(R u15 Z706 15),Z5429,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,Z6486,Z1712,Z1712⟩,⟨(R u124 Z2697 124),(R Z7683 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4230,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1976,(R Z6937 u31 31),Z1976,Z1976⟩,(R u128 Z2900 128)⟩,⟨⟨Z304,(R (R Z4560 u42 42) u106 106),Z304,Z304⟩,⟨(R u121 Z1265 121),Z5974,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2267 u60 60),(R Z7235 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u4 Z548 4),Z5294,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1429 124),(R Z6254 u94 94),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2498,Z7472,Z2498,Z2498⟩,Z3424⟩,⟨⟨Z811,Z5481,Z811,Z811⟩,⟨Z1782,(R Z6562 u94 94),Z1782,Z1782⟩,⟨(R u53 Z2727 53),(R (R (R Z7737 u31 31) u46 46) u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4292,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1118 86),(R (R Z5755 u42 42) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2056,(R (R Z7005 u31 31) u46 46),Z2056,Z2056⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4584 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,Z6042,Z1311,Z1311⟩,⟨Z2325,Z7294,Z2325,Z2325⟩,Z3158⟩,⟨⟨(R u68 Z587 68),Z5338,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u94 94),Z6326,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2585,(R (R Z7535 u31 31) u46 46),Z2585,Z2585⟩,Z3539⟩,⟨⟨(R u86 Z895 86),(R (R Z5542 u42 42) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1825 4),Z6646,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R (R Z7792 u31 31) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4362,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R (R Z5775 u42 42) u106 106),Z1158,Z1158⟩,⟨(R u57 Z2100 57),(R Z7114 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z418 65),Z4680,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨(R u78 Z2384 78),(R Z7395 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩,⟨⟨(R u78 Z679 78),(R (R Z5380 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1620 32),Z6406,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2649,(R (R Z7643 u31 31) u94 94),Z2649,Z2649⟩,Z3601⟩,⟨⟨Z956,(R Z5565 u127 127),Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z6761 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2785 117),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5687,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,Z6910,Z1952,Z1952⟩,Z2878⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4516 u42 42) u103 103) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1205 u22 22),Z5830,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2233,(R Z7193 u31 31),Z2233,Z2233⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u15 Z505 15),(R Z5266 u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1390,Z6206,Z1390,Z1390⟩,⟨(R u128 Z2486 128),(R (R Z7449 u46 46) u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3376⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5462 u103 103),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1741,Z6510,Z1741,Z1741⟩,⟨(R u124 Z2703 124),(R (R Z7694 u47 47) u94 94),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4246,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5730 u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2003 u47 47),(R Z6942 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2904⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4564 u42 42) u106 106),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1274 121),(R Z5990 u94 94),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2278 124),(R (R Z7254 u47 47) u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u4 Z557 4),(R Z5302 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),Z6270,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7479 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3465⟩,⟨⟨(R u65 Z843 65),(R Z5493 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R (R Z6590 u31 31) u47 47),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R (R Z7751 u47 47) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4308,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1125 86),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2071,(R (R Z7031 u46 46) u47 47),Z2071,Z2071⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,(R Z6062 u94 94),Z1317,Z1317⟩,⟨Z2332,Z7300,Z2332,Z2332⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z599,Z5359,Z599,Z599⟩,⟨Z1507,Z6342,Z1507,Z1507⟩,⟨Z2607,(R Z7574 u46 46),Z2607,Z2607⟩,Z3572⟩,⟨⟨(R u86 Z903 86),(R (R Z5546 u42 42) u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1833 4),Z6666,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7824 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4381 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1163,Z1163⟩,⟨(R u121 Z2126 121),(R (R Z7128 u31 31) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z427 65),(R Z4708 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1367 u31 31),(R Z6134 u31 31),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2395 u106 106),Z7418,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3323⟩,⟨⟨(R u78 Z685 78),Z5391,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6422,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2662,(R Z7647 u94 94),Z2662,Z2662⟩,Z3615⟩,⟨⟨Z966,Z5575,Z966,Z966⟩,⟨Z1871,(R Z6790 u47 47),Z1871,Z1871⟩,(R u117 (R u86 Z2789 86) 117),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5657 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z6864,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z206 65),Z4408,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,Z5794,Z1174,Z1174⟩,⟨(R Z2212 u47 47),(R Z7160 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z2979 121)⟩,⟨⟨Z440,Z5220,Z440,Z440⟩,⟨Z1373,(R Z6154 u46 46),Z1373,Z1373⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7428,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3339⟩,⟨⟨(R u78 Z696 78),Z5404,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),Z6450,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,(R (R Z7656 u31 31) u46 46),Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z5701 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R Z6923 u31 31),Z1965,Z1965⟩,(R Z2885 u64 64)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4540 u103 103),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1224 86),(R Z5856 u127 127),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2239,(R Z7198 u46 46),Z2239,Z2239⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z535,(R (R Z5275 u42 42) u106 106),Z535,Z535⟩,⟨(R u32 Z1395 32),(R Z6224 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2491,(R (R Z7458 u31 31) u47 47),Z2491,Z2491⟩,Z3412⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5467 u42 42) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1762 u106 106),(R (R Z6534 u31 31) u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2709 124),(R Z7720 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4260,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5737 u103 103) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2036,(R Z6972 u94 94),Z2036,Z2036⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4570 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1282,Z6010,Z1282,Z1282⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7275 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z5329 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u31 31),Z6298,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7486 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩,⟨⟨Z864,Z5525,Z864,Z864⟩,⟨(R Z1813 u103 103),Z6610,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4330 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R (R Z5766 u42 42) u106 106),Z1132,Z1132⟩,⟨(R Z2078 u103 103),(R Z7049 u46 46),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),(R Z4620 u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,Z6078,Z1334,Z1334⟩,⟨Z2344,(R Z7340 u47 47),Z2344,Z2344⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z5371 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6370,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2623,(R Z7620 u47 47),Z2623,Z2623⟩,Z3586⟩,⟨⟨Z935,Z5552,Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z6694 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R (R Z7843 u46 46) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z5665 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1919 u103 103),(R Z6898 u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z213 65),(R (R Z4474 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z5806 u127 127),Z1179,Z1179⟩,⟨Z2222,(R Z7179 u31 31),Z2222,Z2222⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5247 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1379,Z6174,Z1379,Z1379⟩,⟨Z2472,Z7438,Z2472,Z2472⟩,Z3353⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5417 u127 127),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1700 65),Z6470,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),(R Z7675 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4213 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1973,Z6933,Z1973,Z1973⟩,Z2895⟩,⟨⟨(R u15 Z290 15),(R (R Z4556 u42 42) u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),(R Z7224 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z544 u79 79),Z5285,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1422,Z6242,Z1422,Z1422⟩,⟨Z2495,Z7466,Z2495,Z2495⟩,Z3418⟩,⟨⟨(R u78 Z797 78),Z5473,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1770,(R Z6550 u94 94),Z1770,Z1770⟩,⟨(R u53 Z2724 53),(R (R Z7734 u31 31) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4274 u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5748 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2044,(R Z6989 u47 47),Z2044,Z2044⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4576 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z6030,Z1302,Z1302⟩,⟨(R Z2321 u47 47),(R (R Z7287 u46 46) u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z581 68),Z5333,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1495 u94 94),(R Z6314 u31 31),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2581,(R (R Z7522 u31 31) u94 94),Z2581,Z2581⟩,Z3501⟩,⟨⟨(R Z887 u22 22),(R Z5535 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1817 u103 103),Z6630,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2744 117),(R (R Z7787 u31 31) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4352,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1153 u31 31),(R (R Z5770 u42 42) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2082,(R Z7079 u47 47),Z2082,Z2082⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z396 1),Z4656,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1338,Z6106,Z1338,Z1338⟩,⟨Z2376,(R (R Z7367 u31 31) u47 47),Z2376,Z2376⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u78 Z635 78),(R (R Z5375 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6390 u47 47),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2646,Z7637,Z2646,Z2646⟩,Z3594⟩,⟨⟨Z942,(R Z5558 u127 127),Z942,Z942⟩,⟨(R u68 Z1857 68),Z6740,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2782 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R Z5670 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),Z6906,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2845 117)⟩,⟨⟨Z225,Z4499,Z225,Z225⟩,⟨(R u32 Z1191 32),(R Z5822 u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2228,Z7189,Z2228,Z2228⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5258 u42 42) u103 103) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1387,(R Z6194 u94 94),Z1387,Z1387⟩,⟨(R u128 Z2483 128),Z7442,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3372⟩,⟨⟨(R u15 Z707 15),(R (R Z5444 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1718,(R Z6494 u94 94),Z1718,Z1718⟩,⟨Z2698,(R (R Z7688 u31 31) u94 94),Z2698,Z2698⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4232,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1044 u22 22),(R (R (R Z5715 u42 42) u103 103) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1984,Z6939,Z1984,Z1984⟩,Z2901⟩,⟨⟨(R Z328 u79 79),(R (R Z4561 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z7245 u47 47),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u4 Z551 4),Z5296,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1430 124),(R Z6258 u31 31),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u128 Z2499 128),(R Z7475 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3425⟩,⟨⟨(R u1 Z814 1),Z5482,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z6570 u31 31),Z1787,Z1787⟩,⟨(R u53 Z2728 53),(R (R (R Z7738 u31 31) u47 47) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4296,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1121 86),(R (R Z5756 u42 42) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2067,(R (R Z7006 u31 31) u47 47),Z2067,Z2067⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4585 u42 42) u106 106) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,Z6046,Z1313,Z1313⟩,⟨Z2326,Z7295,Z2326,Z2326⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z5339 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z6330,Z1499,Z1499⟩,⟨Z2601,(R (R Z7536 u31 31) u47 47),Z2601,Z2601⟩,Z3540⟩,⟨⟨(R u86 Z897 86),(R (R Z5543 u42 42) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1827 4),Z6654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),(R (R Z7794 u31 31) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4363,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R (R Z5777 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u121 Z2121 121),Z7122,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2946⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,Z6122,Z1349,Z1349⟩,⟨(R u78 Z2389 78),Z7412,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3317⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1623 32),(R Z6410 u94 94),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,(R Z7644 u94 94),Z2658,Z2658⟩,Z3602⟩,⟨⟨Z958,Z5566,Z958,Z958⟩,⟨(R u68 Z1863 68),(R Z6770 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u86 Z2786 86) 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z5692 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,Z6911,Z1955,Z1955⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4520 u103 103),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1209 86),Z5841,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2234,Z7194,Z2234,Z2234⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z512 15),(R (R Z5267 u103 103) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1391,Z6210,Z1391,Z1391⟩,⟨Z2487,(R (R Z7450 u47 47) u94 94),Z2487,Z2487⟩,Z3378⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5463 u103 103) u127 127),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1744,Z6514,Z1744,Z1744⟩,⟨Z2704,(R Z7699 u31 31),Z2704,Z2704⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4248,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5731 u103 103) u127 127),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2030,(R Z6943 u47 47),Z2030,Z2030⟩,(R u128 Z2905 128)⟩,⟨⟨Z334,(R (R Z4565 u42 42) u106 106),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5994 u31 31),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2285 124),(R Z7259 u31 31),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u4 Z560 4),Z5305,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6274,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7480 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3467⟩,⟨⟨(R u65 Z845 65),Z5501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,(R (R Z6592 u31 31) u47 47),Z1793,Z1793⟩,⟨(R u53 Z2735 53),(R (R Z7755 u46 46) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4314,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5761 u42 42) u106 106),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2072,(R Z7034 u47 47),Z2072,Z2072⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z372 68),Z4592,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,(R Z6065 u31 31),Z1322,Z1322⟩,⟨Z2334,Z7301,Z2334,Z2334⟩,(R Z3183 u46 46)⟩,⟨⟨(R u15 Z611 15),Z5361,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1513 32),Z6350,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2608,(R (R Z7588 u31 31) u94 94),Z2608,Z2608⟩,Z3574⟩,⟨⟨(R u86 Z908 86),(R (R Z5547 u42 42) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),(R Z6674 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R (R Z7827 u46 46) u47 47),Z2753,Z2753⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4382 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,(R (R Z5784 u42 42) u106 106),Z1164,Z1164⟩,⟨(R u121 Z2128 121),(R Z7131 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u65 Z428 65),Z4716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z6138,Z1368,Z1368⟩,⟨Z2428,(R Z7420 u47 47),Z2428,Z2428⟩,Z3325⟩,⟨⟨(R u78 Z687 78),Z5392,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6426,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2663,(R (R Z7648 u46 46) u94 94),Z2663,Z2663⟩,Z3619⟩,⟨⟨Z967,(R Z5576 u127 127),Z967,Z967⟩,⟨(R u53 Z1874 53),(R Z6819 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2807 53),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R Z5662 u103 103) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z6869,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z207 65),Z4414,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z5800,Z1176,Z1176⟩,⟨(R Z2215 u47 47),(R (R Z7167 u46 46) u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z461 u14 14),(R Z5224 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1374,(R Z6158 u47 47),Z1374,Z1374⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7430 u46 46),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3341⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5406,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1692 65),(R Z6454 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R (R Z7657 u31 31) u47 47),Z2678,Z2678⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z5703,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z6925,Z1968,Z1968⟩,(R u128 Z2890 128)⟩,⟨⟨(R u86 Z270 86),(R Z4548 u103 103),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R Z1233 u96 96),(R Z5871 u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2240,(R Z7199 u47 47),Z2240,Z2240⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5276 u42 42) u106 106) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1405 32),Z6226,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u128 Z2492 128),Z7461,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3413⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5469 u42 42) u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1763 u106 106),(R Z6538 u94 94),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2710 124),(R (R Z7727 u46 46) u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4268,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5741 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,(R Z6978 u46 46),Z2038,Z2038⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4572 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z6014 u46 46),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7279 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z5330 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1473 u31 31),Z6302,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2560,(R Z7502 u94 94),Z2560,Z2560⟩,Z3495⟩,⟨⟨Z873,Z5530,Z873,Z873⟩,⟨(R Z1814 u103 103),(R Z6614 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),(R (R Z7773 u31 31) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4332 u42 42) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1135,Z1135⟩,⟨(R Z2079 u103 103),Z7071,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R Z1335 u94 94),(R Z6086 u46 46),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2345,(R (R Z7353 u31 31) u94 94),Z2345,Z2345⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u78 Z632 78),(R (R Z5372 u103 103) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6378,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2634,(R (R Z7627 u46 46) u47 47),Z2634,Z2634⟩,Z3589⟩,⟨⟨Z938,Z5553,Z938,Z938⟩,⟨(R u68 Z1851 68),Z6716,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R (R Z7849 u46 46) u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5666 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z214 65),(R (R Z4476 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5809,Z1180,Z1180⟩,⟨Z2224,Z7181,Z2224,Z2224⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z467 78),(R (R Z5248 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1384,Z6178,Z1384,Z1384⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7439,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3355⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5420 u103 103),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1703 65),Z6474,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,(R Z7678 u46 46),Z2693,Z2693⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4214 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z6934,Z1974,Z1974⟩,(R u128 Z2896 128)⟩,⟨⟨(R u15 Z296 15),(R (R Z4557 u42 42) u106 106),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u57 Z1244 57),Z5966,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z7228 u94 94),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z545 u79 79),Z5290,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1423,Z6246,Z1423,Z1423⟩,⟨(R u128 Z2496 128),Z7469,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3420⟩,⟨⟨(R u78 Z799 78),Z5476,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1773,(R (R Z6554 u46 46) u94 94),Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R (R Z7735 u31 31) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4276 u42 42) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5749 u103 103) u127 127),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2052,(R (R Z6992 u31 31) u94 94),Z2052,Z2052⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4581 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z6034,Z1305,Z1305⟩,⟨Z2322,(R Z7288 u46 46),Z2322,Z2322⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z583 68),Z5334,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u94 94),Z6318,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2582,(R Z7525 u94 94),Z2582,Z2582⟩,Z3505⟩,⟨⟨(R Z890 u22 22),(R Z5540 u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R (R Z7788 u31 31) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4356,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1154 u31 31),(R (R Z5772 u42 42) u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,Z7089,Z2083,Z2083⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z405 1),Z4668,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1339 u94 94),Z6110,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2378 78),(R Z7385 u47 47),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z644,(R (R Z5376 u42 42) u106 106),Z644,Z644⟩,⟨(R u32 Z1617 32),Z6394,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2647,(R Z7639 u46 46),Z2647,Z2647⟩,Z3595⟩,⟨⟨Z945,Z5560,Z945,Z945⟩,⟨(R u68 Z1859 68),(R Z6745 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 (R u86 Z2783 86) 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R Z6907 u94 94),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2857 u103 103) u127 127)⟩,⟨⟨Z228,(R Z4512 u127 127),Z228,Z228⟩,⟨(R u32 Z1200 32),Z5826,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,Z7190,Z2230,Z2230⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z493,(R Z5261 u103 103),Z493,Z493⟩,⟨Z1388,(R Z6198 u31 31),Z1388,Z1388⟩,⟨Z2484,(R (R Z7444 u31 31) u94 94),Z2484,Z2484⟩,Z3373⟩,⟨⟨(R u15 Z710 15),Z5446,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1734 u42 42),(R Z6498 u31 31),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2700 124),(R Z7691 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4236,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R (R Z5716 u42 42) u103 103) u106 106) u127 127),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1998 u47 47),Z6940,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u128 Z2902 128)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4562 u42 42) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),Z5982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2274 124),(R (R Z7248 u31 31) u94 94),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u4 Z554 4),(R Z5297 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),Z6262,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u128 Z2500 128),(R Z7476 u47 47),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3427⟩,⟨⟨(R u1 Z823 1),Z5486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z6578 u31 31),Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R (R Z7739 u31 31) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4300,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5757 u42 42) u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2068,(R Z7024 u47 47),Z2068,Z2068⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1314,Z6050,Z1314,Z1314⟩,⟨Z2328,Z7296,Z2328,Z2328⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z590 68),(R (R Z5353 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1501 32),(R Z6334 u46 46),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2602,(R (R Z7561 u46 46) u47 47),Z2602,Z2602⟩,Z3550⟩,⟨⟨Z899,(R (R Z5544 u42 42) u106 106),Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z6658 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),(R (R Z7812 u46 46) u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4364,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z7123,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u31 31),Z6126,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u78 Z2390 78),(R Z7413 u94 94),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3319⟩,⟨⟨(R u78 Z682 78),Z5388,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6414 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2660,(R Z7645 u94 94),Z2660,Z2660⟩,Z3613⟩,⟨⟨Z961,Z5570,Z961,Z961⟩,⟨(R u68 Z1864 68),Z6787,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2787 117),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3934 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z5694,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R Z6914 u47 47),Z1957,Z1957⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4528 u103 103),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1211 86),Z5845,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2236,Z7195,Z2236,Z2236⟩,(R u121 Z3040 121)⟩,⟨⟨Z517,(R (R Z5268 u42 42) u106 106),Z517,Z517⟩,⟨Z1392,Z6214,Z1392,Z1392⟩,⟨(R u128 Z2488 128),(R Z7455 u31 31),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3380⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5464 u42 42) u106 106),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1750,(R Z6518 u46 46),Z1750,Z1750⟩,⟨Z2705,(R Z7700 u31 31),Z2705,Z2705⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4252 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5732 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2032,Z6944,Z2032,Z2032⟩,Z2908⟩,⟨⟨(R u4 Z335 4),(R (R Z4566 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),Z5998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2287 124),(R (R Z7261 u31 31) u46 46),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u4 Z561 4),(R Z5306 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1455,(R Z6278 u46 46),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7481,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨(R u65 Z849 65),(R Z5505 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,(R Z6594 u31 31),Z1794,Z1794⟩,⟨(R u53 Z2736 53),(R (R Z7756 u47 47) u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4316,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5762 u42 42) u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2073,Z7038,Z2073,Z2073⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z373 68),Z4596,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R Z6066 u31 31),Z1328,Z1328⟩,⟨Z2336,(R Z7304 u47 47),Z2336,Z2336⟩,(R u128 Z3196 128)⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1525 u14 14) u22 22),Z6358,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2609,(R Z7599 u31 31),Z2609,Z2609⟩,Z3575⟩,⟨⟨Z914,(R (R Z5549 u42 42) u106 106),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z6678 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R Z7834 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4396,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1165,Z1165⟩,⟨(R Z2131 u106 106),(R (R Z7133 u46 46) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u65 Z430 65),(R Z4720 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z6142,Z1369,Z1369⟩,⟨(R (R Z2448 u103 103) u127 127),Z7421,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3331⟩,⟨⟨(R u78 Z689 78),Z5395,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6430,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2665,(R (R Z7649 u47 47) u94 94),Z2665,Z2665⟩,Z3620⟩,⟨⟨Z968,Z5582,Z968,Z968⟩,⟨(R u53 Z1879 53),(R Z6825 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2808 53),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R Z5663 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z6871 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z208 65),Z4416,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z5802,Z1177,Z1177⟩,⟨Z2219,Z7176,Z2219,Z2219⟩,Z2999⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5225 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1375,Z6162,Z1375,Z1375⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z7431 u47 47),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3351⟩,⟨⟨(R u78 Z700 78),Z5410,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1694 65),(R Z6456 u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u60 60),(R Z7669 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z5704 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z6926,Z1971,Z1971⟩,(R u128 Z2893 128)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4552 u103 103) u127 127),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2241,Z7200,Z2241,Z2241⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z541 u79 79),Z5277,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1406 32),Z6234,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2493,Z7462,Z2493,Z2493⟩,Z3415⟩,⟨⟨(R u32 Z777 32),(R (R Z5471 u42 42) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1764 u106 106),(R Z6542 u94 94),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2715,(R Z7730 u47 47),Z2715,Z2715⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4272 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5742 u103 103) u127 127),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2040,(R Z6979 u47 47),Z2040,Z2040⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4573 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,(R Z6018 u47 47),Z1299,Z1299⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7280 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z577 68),Z5331,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,Z6306,Z1485,Z1485⟩,⟨Z2573,(R Z7508 u46 46),Z2573,Z2573⟩,Z3498⟩,⟨⟨Z879,(R Z5531 u127 127),Z879,Z879⟩,⟨Z1815,(R Z6618 u47 47),Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R Z7782 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4340,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1150 u31 31),(R (R Z5768 u42 42) u106 106),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2080 u103 103),Z7077,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4641,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),(R Z6090 u47 47),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2346,(R Z7362 u31 31),Z2346,Z2346⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u78 Z633 78),(R (R Z5373 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6382,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2635,(R Z7633 u94 94),Z2635,Z2635⟩,Z3591⟩,⟨⟨Z940,Z5554,Z940,Z940⟩,⟨(R u68 Z1853 68),Z6720,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2761 53),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z5667 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1925,Z6904,Z1925,Z1925⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z218 65),Z4490,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5818,Z1181,Z1181⟩,⟨Z2225,Z7182,Z2225,Z2225⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z472 78),Z5251,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1385,Z6182,Z1385,Z1385⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7440 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3357⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5421 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1706,(R Z6478 u46 46),Z1706,Z1706⟩,⟨(R u124 Z2694 124),(R (R Z7682 u46 46) u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4224,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,Z6935,Z1975,Z1975⟩,(R u128 Z2899 128)⟩,⟨⟨(R u15 Z301 15),(R (R Z4558 u42 42) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),Z5970,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7234 u46 46),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z546,(R Z5291 u127 127),Z546,Z546⟩,⟨(R u124 Z1424 124),Z6250,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u128 Z2497 128),(R Z7470 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3422⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5479,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1776,(R (R Z6558 u47 47) u94 94),Z1776,Z1776⟩,⟨(R u53 Z2726 53),(R (R Z7736 u31 31) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4288,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1115 86),(R (R Z5753 u42 42) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2053,(R (R Z6998 u47 47) u94 94),Z2053,Z2053⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4582 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,Z6038,Z1310,Z1310⟩,⟨Z2323,(R Z7290 u47 47),Z2323,Z2323⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),Z5336,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u94 94),Z6322,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2583,(R Z7533 u31 31),Z2583,Z2583⟩,Z3524⟩,⟨⟨(R u86 Z891 86),(R (R Z5541 u103 103) u127 127),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1822 4),(R Z6642 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R (R (R Z7791 u31 31) u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4361,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1157,Z1157⟩,⟨(R u57 Z2095 57),(R Z7108 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z415 65),(R Z4672 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),Z6114,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u78 Z2383 78),(R (R Z7392 u46 46) u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z651 u79 79),(R (R Z5378 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1618 32),Z6402,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2648,(R Z7640 u47 47),Z2648,Z2648⟩,Z3596⟩,⟨⟨Z954,Z5564,Z954,Z954⟩,⟨(R u68 Z1860 68),Z6753,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2784 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z5686 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z6908 u31 31),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2859⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R (R Z4514 u42 42) u103 103) u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),(R Z5827 u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2232,Z7191,Z2232,Z2232⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u15 Z499 15),(R Z5264 u103 103),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1389,Z6202,Z1389,Z1389⟩,⟨Z2485,(R Z7447 u94 94),Z2485,Z2485⟩,Z3375⟩,⟨⟨(R u15 Z716 15),(R Z5453 u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1736 u42 42),Z6502,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2701 124),(R (R Z7693 u46 46) u94 94),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4238,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5723 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2001 u47 47),Z6941,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u128 Z2903 128)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4563 u42 42) u106 106),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),Z5986,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2276 124),(R (R Z7253 u46 46) u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u4 Z555 4),Z5301,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),Z6266,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2502,Z7477,Z2502,Z2502⟩,Z3430⟩,⟨⟨(R u65 Z840 65),Z5492,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,(R Z6582 u31 31),Z1789,Z1789⟩,⟨(R u53 Z2731 53),(R (R Z7744 u46 46) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4306,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z5759 u42 42) u106 106),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2070,(R Z7028 u47 47),Z2070,Z2070⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z6054,Z1316,Z1316⟩,⟨Z2330,(R Z7298 u31 31),Z2330,Z2330⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z592 68),Z5355,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1504 32),(R Z6338 u47 47),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2606,(R Z7568 u94 94),Z2606,Z2606⟩,Z3566⟩,⟨⟨(R u86 Z901 86),(R (R Z5545 u42 42) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1831 4),(R Z6662 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7820 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3797⟩⟩,⟨⟨⟨Z175,Z4374,Z175,Z175⟩,⟨Z1162,(R (R Z5781 u42 42) u106 106),Z1162,Z1162⟩,⟨(R u121 Z2125 121),(R Z7124 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u31 31),(R Z6130 u94 94),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u78 Z2394 78),Z7415,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3321⟩,⟨⟨(R u78 Z683 78),Z5390,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6418,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2661,(R Z7646 u94 94),Z2661,Z2661⟩,Z3614⟩,⟨⟨Z964,(R Z5571 u127 127),Z964,Z964⟩,⟨Z1865,(R Z6789 u46 46),Z1865,Z1865⟩,(R u117 (R u86 Z2788 86) 117),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4192,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z5696,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,Z6920,Z1961,Z1961⟩,(R Z2883 u64 64)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4532 u103 103),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1212 86),(R Z5846 u127 127),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2237,Z7196,Z2237,Z2237⟩,(R u121 Z3041 121)⟩,⟨⟨Z522,(R (R Z5269 u42 42) u106 106),Z522,Z522⟩,⟨Z1393,(R Z6218 u46 46),Z1393,Z1393⟩,⟨Z2489,(R Z7456 u31 31),Z2489,Z2489⟩,Z3382⟩,⟨⟨Z758,(R (R Z5465 u42 42) u106 106),Z758,Z758⟩,⟨(R Z1760 u106 106),(R Z6522 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2706 124),(R (R Z7701 u31 31) u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4256,Z88,Z88⟩,⟨(R u117 Z1064 117),(R Z5733 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2033,(R Z6962 u31 31),Z2033,Z2033⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4568 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u106 106),(R (R Z7262 u31 31) u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z563 4),(R (R Z5317 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u31 31),Z6286,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7483 u46 46) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u65 Z854 65),(R Z5521 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z6602,Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R (R Z7759 u46 46) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4324,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5763 u42 42) u106 106),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2076,(R Z7044 u31 31),Z2076,Z2076⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z377 68),Z4608,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,Z6070,Z1329,Z1329⟩,⟨Z2339,Z7305,Z2339,Z2339⟩,(R Z3209 u94 94)⟩,⟨⟨Z618,(R Z5367 u103 103),Z618,Z618⟩,⟨Z1590,(R Z6362 u94 94),Z1590,Z1590⟩,⟨Z2611,(R (R Z7601 u31 31) u46 46),Z2611,Z2611⟩,Z3577⟩,⟨⟨Z917,(R (R (R Z5550 u42 42) u106 106) u127 127),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6682,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),(R (R Z7837 u46 46) u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4398,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1172,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1172,Z1172⟩,⟨Z2189,(R Z7139 u31 31),Z2189,Z2189⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u65 Z431 65),Z5194,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z6146,Z1370,Z1370⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7424 u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3333⟩,⟨⟨(R u78 Z691 78),(R Z5396 u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1663 1),(R Z6434 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7650 u94 94),Z2666,Z2666⟩,Z3632⟩,⟨⟨Z969,(R Z5586 u127 127),Z969,Z969⟩,⟨(R u53 Z1885 53),(R (R Z6839 u31 31) u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2809 53),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26308 ok26308)
