import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37346 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 720654011879129102) (lf 90117)) (node (lf 88521357615247) (lf 117656804786262) (lf 140748494962724) (lf 88521357615247)) (node (lf 8523341871) (lf 7896134300734210031662) (lf 8523341871) (lf 8523341871)) (node (lf 12913288354633530064926) (lf 139646433427568) (lf 12913288354633530064926) (lf 12913288354633530064926))) (node (node (lf 1384601) (lf 3227973) (lf 8560027921910960783380) (lf 1384601)) (node (lf 2751782949) (lf 7527055295275178770462) (lf 8560136028093227171896) (lf 2751782949)) (node (lf 127008023060679) (lf 963869283820683316) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542568) (lf 1022424877887946778) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10805715085) (lf 3408255) (lf 8560081966206000955414) (lf 10805715085)) (node (lf 96218744414351) (lf 1026907584512950302) (lf 140751447752784) (lf 96218744414351)) (node (lf 1062963875027697860) (lf 138546787582006) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129454063665) (lf 124806918537272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 98964972421172) (lf 7010555469509138186272) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 963883575726948396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154915823764) (lf 8486466157483194499150) (lf 134154915823764) (lf 134154915823764)) (node (lf 1024123) (lf 8560009903114404757516) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204359) (lf 3244315) (lf 8560081961807954444302) (lf 1204359)) (node (lf 2214846481) (lf 1144034161046044762) (lf 8560145025396877279270) (lf 2214846481)) (node (lf 105015844126878) (lf 9371927869829187059758) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859779) (lf 1022425976460066828) (lf 1859779) (lf 1859779))) (node (node (lf 10403045515) (lf 3277145) (lf 828743701471100948) (lf 10403045515)) (node (lf 15637749925) (lf 927828389891850270) (lf 1153035866164822072) (lf 15637749925)) (node (lf 7047028805) (lf 98964100481076) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 124805307924512) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 1026907583170199557) (lf 1153030366324899862) (lf 12013707411)) (node (lf 62125695672337) (lf 963865983540641836) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858267791) (lf 8043744288718243676218) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 1022431477373730878) (lf 2023669) (lf 2023669))) (node (node (lf 14698143899) (lf 112159112134710) (lf 7674692299359418548256) (lf 14698143899)) (node (lf 12416516248) (lf 1035947767908483116) (lf 12416516248) (lf 12416516248)) (node (lf 118211661586583) (lf 113257751642190) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975724) (lf 1153018271025725452) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1220741) (lf 3457325) (lf 1153035863346249742) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1135033558861054054) (lf 1153022671488221232) (lf 8338730055520019054755)) (node (lf 1441185969646010400) (lf 981883680853508148) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1892455) (lf 1022425976594284558) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3457387) (lf 8560262109091584475156) (lf 1171471)) (node (lf 837765199679471754) (lf 9297996769550045495326) (lf 8560226102284798001212) (lf 837765199679471754)) (node (lf 6107537483) (lf 112157702848566) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 1022413883576811558) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220755) (lf 112159246352428) (lf 1153011674895384602) (lf 1220755)) (node (lf 12550840499) (lf 98963563118636) (lf 12550840499) (lf 12550840499)) (node (lf 7583965257) (lf 1035930176393625658) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 140752723771472) (lf 2007157) (lf 2007157))) (node (node (lf 12684845197) (lf 102262634921991) (lf 1153030366995988512) (lf 12684845197)) (node (lf 105015911276699) (lf 139646433361964) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398278171) (lf 117655798153302) (lf 51133398278171) (lf 51133398278171)) (node (lf 1148555360443678910) (lf 1153040261258608652) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 335889) (lf 3309881) (lf 7674539170375017906196) (lf 335889)) (node (lf 8412526037914533249156) (lf 810734797835304990) (lf 7674737344151785357360) (lf 8412526037914533249156)) (node (lf 13490495683) (lf 7600977391653600460852) (lf 13490495683) (lf 13490495683)) (node (lf 1908841) (lf 124804502618132) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7674566193072293806102) (lf 7600842263877932630150)) (node (lf 34637904994343) (lf 927828392710619166) (lf 1044942872669552708) (lf 34637904994343)) (node (lf 42336231399437) (lf 1035947767908483126) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 936845486160740400) (lf 8523735143) (lf 8523735143))) (node (node (lf 963857191810515078) (lf 810743599364210734) (lf 1153035864151556122) (lf 963857191810515078)) (node (lf 103915996995733) (lf 981886979388424236) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728707) (lf 9298122895628379537484) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121431) (lf 981897977390645326) (lf 8560081973902582349860) (lf 34636831121431)) (node (lf 8389107757) (lf 95665028251694) (lf 8389107757) (lf 8389107757)) (node (lf 745503) (lf 1144034160576168026) (lf 745503) (lf 745503)) (node (lf 3383707) (lf 7305586271203111387150) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3227925) (lf 7674584203072756809742) (lf 548871)) (node (lf 105014166282383) (lf 1135024762902249558) (lf 7674638259462424887334) (lf 105014166282383)) (node (lf 69823216705591) (lf 927837188266770478) (lf 69823216705591) (lf 69823216705591)) (node (lf 729169) (lf 1022395190134030348) (lf 729169) (lf 729169))) (node (node (lf 1138699) (lf 3162439) (lf 7969741118750436147220) (lf 1138699)) (node (lf 3288670245) (lf 9371729702649489375262) (lf 7969849224932702535736) (lf 3288670245)) (node (lf 127008023109831) (lf 8412697181293080428596) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108407095464) (lf 1044959918455324698) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14027071633) (lf 8925839367) (lf 7969822184643240591382) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 9371981904228622581790) (lf 1153049062452035672) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 7896125300132025040954) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488242360368) (lf 140749837197368) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563942553) (lf 981883683739484212) (lf 7969786161343779700768) (lf 14563942553)) (node (lf 3825655861) (lf 113257214492716) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9371909873022863589454) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 7674584201973245181964) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3227941) (lf 8560117990604973473806) (lf 1335435)) (node (lf 10805829785) (lf 125353251962980) (lf 8560226090190170095654) (lf 10805829785)) (node (lf 139650795946142) (lf 9371972905825460846638) (lf 139650795946142) (lf 139650795946142)) (node (lf 64328208785445) (lf 1044959917515800588) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13624369291) (lf 3375461) (lf 8560136008302017871892) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 1035914782559354910) (lf 1044936275599786040) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1144013269855305780) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 1022408385884373028) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 86870344990750) (lf 1153035863883120662) (lf 14161207443)) (node (lf 97318457376912) (lf 95665028186156) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071971074416656582) (lf 963872582892437562) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 140752723623998) (lf 2007219) (lf 2007219))) (node (node (lf 14698111115) (lf 8926396470) (lf 7969849211738563002400) (lf 14698111115)) (node (lf 34638576115739) (lf 1144034160575987756) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108004270019068054) (lf 9372081009808703979598) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1139548161054703804) (lf 1153022669072302092) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 188423) (lf 3457327) (lf 140747018567694) (lf 188423)) (node (lf 55528894341157) (lf 8926462064) (lf 8560136023695180660784) (lf 55528894341157)) (node (lf 1597507) (lf 98964100005940) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 124804099964942) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723237347941498886) (lf 3375473) (lf 1153049057888632852) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 8043699237328807100446) (lf 140750105575484) (lf 26941055082509)) (node (lf 13893214411) (lf 1026933971449659446) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 1022424878693253158) (lf 8389501005) (lf 8389501005))) (node (node (lf 1482901) (lf 119855693643820) (lf 7674638252865355120666) (lf 1482901)) (node (lf 12550824083) (lf 102258474139692) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 102262635364410) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 127558583386204) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684796045) (lf 927853682350473292) (lf 1153035864554209312) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 810743594062610478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 137453652033738) (lf 1144031961552978006) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249059068) (lf 5682263785514463297550) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 6493974571253223391252) (lf 79791760605869320014184452)) (node (lf 56628540203047) (lf 927828389891768350) (lf 936845485690978352) (lf 56628540203047)) (node (lf 13758963909) (lf 918833287546896436) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243913) (lf 1022405086409916438) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473615) (lf 3473785) (lf 1153009475603660822) (lf 3288473615)) (node (lf 34637770711055) (lf 8412679154799943008286) (lf 936857580318883910) (lf 34637770711055)) (node (lf 51132727140365) (lf 1035953265466703926) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 124806381666352) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 918829990421299246) (lf 7010501426313609642016) (lf 3825410071)) (node (lf 103915996881045) (lf 102262634922028) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 8486529206778466173004) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 5903633720499123699724) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128799) (lf 113258758275150) (lf 7305739405685070168100) (lf 4228128799)) (node (lf 16980091067) (lf 7600896323561772761134) (lf 16980091067) (lf 16980091067)) (node (lf 1040463) (lf 1035953266674679908) (lf 1040463) (lf 1040463)) (node (lf 3260681) (lf 6493947546356924235790) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 7305658328797149446158) (lf 286739)) (node (lf 105014031999119) (lf 1035947769988956250) (lf 7010591501604692099110) (lf 105014031999119)) (node (lf 34638307647519) (lf 8486466139891008454702) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241853473) (lf 1022405085738827788) (lf 6241853473) (lf 6241853473))) (node (node (lf 5033271307) (lf 3293511) (lf 7231916391796985692180) (lf 5033271307)) (node (lf 7046832169) (lf 7600869293167915466782) (lf 7674728341350577111096) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 9371927873127721943092) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1022413883174158368) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 810734797835190277) (lf 7674692293861860409366) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 1134993975838441502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 9298077849736501100602) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 1022421581634715708) (lf 958515) (lf 958515))) (node (node (lf 50031738707979) (lf 98964972961844) (lf 6936804522011184791584) (lf 50031738707979)) (node (lf 8120639543) (lf 981902372551442476) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 9298140911126400680014) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 8560036924712169029644) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3211559) (lf 1153024868229808142) (lf 1597603)) (node (lf 2617548835) (lf 1135032459349426276) (lf 1153049059096592422) (lf 2617548835)) (node (lf 4228325425) (lf 1135002771931398190) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132933) (lf 1022401787338113038) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797105876965343236) (lf 3359079) (lf 1153025968144105492) (lf 9887797105876965343236)) (node (lf 3959791659) (lf 1144001175226859550) (lf 8560145037491505184828) (lf 3959791659)) (node (lf 14027399365) (lf 981886979388424246) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 1022424878559035428) (lf 2056395) (lf 2056395))) (node (node (lf 1220629) (lf 1134993976442454046) (lf 140747555438614) (lf 1220629)) (node (lf 97318457376912) (lf 98959670804524) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071971074416623758) (lf 981886980865081402) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023603) (lf 1022431477910601798) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 139646903238710) (lf 7305793446681575456800) (lf 120409073901723)) (node (lf 94905178115550791936065562) (lf 1135032458745249836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 8560145011103226118156) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1237127) (lf 3424565) (lf 6493929535256949604372) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 139646903238768) (lf 855780692398161968) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 7896044232040197341236) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1022405086275698708) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113810124972175) (lf 3482023) (lf 7305604289999667413014) (lf 113810124972175)) (node (lf 90671650296583557193433100) (lf 918821193455861790) (lf 1153035866567475262) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 1144027563506122806) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 1022435873809694758) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517438318590189256710) (lf 8926396460) (lf 8560117997202043240474) (lf 84023517438318590189256710)) (node (lf 33538930286613) (lf 119852807667756) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791199888) (lf 7896134317226884448332) (lf 114912791199888) (lf 114912791199888)) (node (lf 2072821) (lf 5903597691702104670220) (lf 2072821) (lf 2072821))) (node (node (lf 103364428988556) (lf 112159112429644) (lf 1044923081460252704) (lf 103364428988556)) (node (lf 4094124085) (lf 810743597954924590) (lf 4094124085) (lf 4094124085)) (node (lf 1126020317460381850) (lf 9298185953719744233562) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 8559955861018387841038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3350935) (lf 7674566191972782178324) (lf 1646727)) (node (lf 88859811120685952419553286) (lf 1035914782559272990) (lf 8560262124484747264048) (lf 88859811120685952419553286)) (node (lf 8412634141899923931268) (lf 7896134304032744914996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227497) (lf 1022425977131155478) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 3375485) (lf 7305658333195195957270) (lf 5435957261)) (node (lf 105015240155307) (lf 9371909846634584522782) (lf 1153040265150922822) (lf 105015240155307)) (node (lf 100344827939109294114947084) (lf 1144039658134208566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1022420481854636088) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 8560027928508030550048) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 963882476215304236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352149) (lf 1035940071998275660) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 8559964867118130970636) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870927) (lf 1135020364721520718) (lf 1153022670682914852) (lf 34636696870927)) (node (lf 4228341815) (lf 8486340039101441851438) (lf 4228341815) (lf 4228341815)) (node (lf 8523571287) (lf 1135032458745413732) (lf 8523571287) (lf 8523571287)) (node (lf 3195149) (lf 7674539167076483022862) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 6936768483318561112078) (lf 1204357)) (node (lf 855771900802154638) (lf 119855693889626) (lf 1153022670817132582) (lf 855771900802154638)) (node (lf 105015911243935) (lf 8412697177994545545262) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 1022418279878557708) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3457357) (lf 792714904452071444) (lf 9597722763)) (node (lf 12416524455) (lf 810734802398773278) (lf 1153030368606601272) (lf 12416524455)) (node (lf 5436416071) (lf 9298185932829023305780) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1022424878290599968) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5570224147) (lf 86865042718727) (lf 8560145016600784257046) (lf 5570224147)) (node (lf 3288719401) (lf 95661135872044) (lf 3288719401) (lf 3288719401)) (node (lf 100949364581849158054887438) (lf 8486430117691059191866) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811091) (lf 124807186972732) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501148682) (lf 1144013270325116980) (lf 828750298540867616) (lf 10404369013426501148682)) (node (lf 101716906541208) (lf 117655797940268) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748119) (lf 1035941171509903438) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050138345532) (lf 7674638245168773726220) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 172037) (lf 3326247) (lf 1153030365788028942) (lf 172037)) (node (lf 12013838499) (lf 1144039658738401380) (lf 7674674293757002055728) (lf 12013838499)) (node (lf 4094107681) (lf 837768490630168628) (lf 4094107681) (lf 4094107681)) (node (lf 9003074085041039229092) (lf 1022413881966198798) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9731940491) (lf 3260777) (lf 1153030366190682132) (lf 9731940491)) (node (lf 12550791339) (lf 8412553054010376405022) (lf 1153029269363392572) (lf 12550791339)) (node (lf 15638077641) (lf 102262634922038) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 124805576359972) (lf 1941613) (lf 1941613))) (node (node (lf 1243022085866012676) (lf 95666571690028) (lf 7674566195271317061658) (lf 1243022085866012676)) (node (lf 3959857203) (lf 963869282075574316) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 8486529196882861523002) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 1022435876628267088) (lf 1859795) (lf 1859795))) (node (node (lf 10805797005) (lf 981886982274367546) (lf 7674737335355692335136) (lf 10805797005)) (node (lf 105016045559963) (lf 1135033558256893996) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 9371972927815693402198) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619886) (lf 1153030365653811212) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 204807) (lf 3408183) (lf 675621314140225556) (lf 204807)) (node (lf 125906229436579) (lf 139646433427463) (lf 7674728336952530599984) (lf 125906229436579)) (node (lf 1613893) (lf 837768494254080052) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1022420479438716948) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 113811198697611) (lf 3424627) (lf 6493974572352735019030) (lf 113811198697611)) (node (lf 90673421238059478307602444) (lf 8043708244528061857822) (lf 140750239793214) (lf 90673421238059478307602444)) (node (lf 14698504331) (lf 117655261069366) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 828759095103651888) (lf 7584211047) (lf 7584211047))) (node (node (lf 711652314142883974) (lf 8053424135) (lf 8560145018799807512602) (lf 711652314142883974)) (node (lf 93091568025198314593337380) (lf 139646432886828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 9371873843126332932172) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 1152999579327774732) (lf 2007221) (lf 2007221))) (node (node (lf 18144022454287) (lf 1135019265344110668) (lf 8560036937906308562980) (lf 18144022454287)) (node (lf 68723570860085) (lf 963865983540707374) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369933) (lf 9298194960918998990938) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 6124994650483552600078) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646725) (lf 3473729) (lf 1153009475469443092) (lf 1646725)) (node (lf 1035920284480454790) (lf 1144001175226777630) (lf 1153049059767681072) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 927840487338524724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1044959918186889238) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3473789) (lf 7231916392896497319958) (lf 9731956877)) (node (lf 105015240155279) (lf 9298140884738121613342) (lf 972891874896052304) (lf 105015240155279)) (node (lf 130306155323589) (lf 1144040757645852726) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 1022431476971077688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893333) (lf 95666438078510) (lf 8560036935707285307424) (lf 10268893333)) (node (lf 34638441930775) (lf 112157702848556) (lf 34638441930775) (lf 34638441930775)) (node (lf 16443449493) (lf 1144026463994839116) (lf 16443449493) (lf 16443449493)) (node (lf 13872496543863466164280) (lf 6493974566855176880140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2080563215) (lf 1026938371710943318) (lf 7674728330355460833316) (lf 2080563215)) (node (lf 4228309039) (lf 9371783754641110941742) (lf 4228309039) (lf 4228309039)) (node (lf 8523571231) (lf 1144040757645934694) (lf 8523571231) (lf 8523571231)) (node (lf 3162383) (lf 6789122473134578204686) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3326223) (lf 8560009904213916385294) (lf 90119)) (node (lf 105014166282395) (lf 117656670634070) (lf 1153049058962374692) (lf 105014166282395)) (node (lf 8523341855) (lf 8043708253324154880046) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 1144052852273938544) (lf 761945) (lf 761945))) (node (node (lf 1646745) (lf 3260741) (lf 1153011674492731412) (lf 1646745)) (node (lf 3288670247) (lf 8043564129339985739806) (lf 1153024871048380472) (lf 3288670247)) (node (lf 118211393151171) (lf 963869284357554228) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 1022425977399590938) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 3441023) (lf 1153018271696814102) (lf 11879456909)) (node (lf 105015105904783) (lf 9371972897029367824414) (lf 1153049061915164752) (lf 105015105904783)) (node (lf 936861435992506508) (lf 139646433427510) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992464) (lf 101163324899384) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393365) (lf 98965106638900) (lf 7231916398394055458848) (lf 12416393365)) (node (lf 93696104703966975552176150) (lf 981897974504865836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070428668052) (lf 963883577471844430) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1040507) (lf 1153009474932572172) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335431) (lf 3277083) (lf 1153018271159943182) (lf 1335431)) (node (lf 270367) (lf 1144034161180262490) (lf 1153025969352065062) (lf 270367)) (node (lf 139650796044462) (lf 8486529190285791756334) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 1022431474018287628) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3359067) (lf 8560117993903508357140) (lf 11476787339)) (node (lf 12416589993) (lf 963857187447685150) (lf 972878680756518968) (lf 12416589993)) (node (lf 5973352521) (lf 1135006070466281524) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 1044959918857977888) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 1026907585385365534) (lf 7969930271034297679894) (lf 14161191059)) (node (lf 7583703081) (lf 981880382318559276) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 8412679170193105797178) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056437) (lf 1022435875420307518) (lf 2056437) (lf 2056437))) (node (node (lf 12550627475) (lf 113258623778870) (lf 8560136014899087638560) (lf 12550627475)) (node (lf 101716906541208) (lf 119854284357676) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804116066455) (lf 1135020364117442638) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 7674674273965792755724) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1351813) (lf 3522861) (lf 972855591012335630) (lf 1351813)) (node (lf 1351717) (lf 1135033558995271782) (lf 7231970450385677025328) (lf 1351717)) (node (lf 1441185969645944864) (lf 1026919677798301748) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 61029942616103) (lf 936826794463068174) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 43433863667727) (lf 3506539) (lf 1153040261795479572) (lf 43433863667727)) (node (lf 26941055131661) (lf 9371783745845017919518) (lf 1153035866433257532) (lf 26941055131661)) (node (lf 5302214723) (lf 112158239719478) (lf 5302214723) (lf 5302214723)) (node (lf 8389501029) (lf 1022418281623388198) (lf 8389501029) (lf 8389501029))) (node (node (lf 12147925139) (lf 113258623778860) (lf 8560036932408750424090) (lf 12147925139)) (node (lf 12148170915) (lf 98964099989548) (lf 12148170915) (lf 12148170915)) (node (lf 7583965201) (lf 1035930176930496570) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 124809066020952) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805747853) (lf 1135009369605242938) (lf 7969930276531855818784) (lf 10805747853)) (node (lf 105015911211163) (lf 138546787581996) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398212635) (lf 1135024762163953750) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249059068) (lf 1044912086343974924) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 598033) (lf 3359035) (lf 8559982885914686996500) (lf 598033)) (node (lf 1026919682161262724) (lf 86865042833438) (lf 8560181059691454447664) (lf 1026919682161262724)) (node (lf 13758931139) (lf 7896125296833490157620) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 1044959918052671508) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 3408249) (lf 7969714098252183502870) (lf 1187857)) (node (lf 26941189316623) (lf 9298086841542593069086) (lf 140750642446404) (lf 26941189316623)) (node (lf 51132458688525) (lf 119854284357686) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 1022431476434206768) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 95666437537838) (lf 1153049058291286042) (lf 1253401)) (node (lf 103916265447589) (lf 1026922976333217836) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 9371909871923351961676) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 1026933973664432206) (lf 1153018272636338212) (lf 2214846487)) (node (lf 68723570810925) (lf 95665565122606) (lf 68723570810925) (lf 68723570810925)) (node (lf 712783) (lf 1135026961187274842) (lf 712783) (lf 712783)) (node (lf 3178761) (lf 7969669057857863204878) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8560027918612425900046) (lf 155659)) (node (lf 87421577519247) (lf 1144031961552699397) (lf 792724800056721446) (lf 87421577519247)) (node (lf 34638576082975) (lf 927837188803641390) (lf 34638576082975) (lf 34638576082975)) (node (lf 729121) (lf 1022398488668962828) (lf 729121) (lf 729121))) (node (node (lf 1006739467) (lf 3211591) (lf 8560036929110215540756) (lf 1006739467)) (node (lf 3825541157) (lf 810734797969588254) (lf 855785090444673080) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 8486484157588052852788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 140754333941786) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 86864371630085) (lf 828744800982728726) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 86869472575518) (lf 140753058463836) (lf 8781442908838841073806)) (node (lf 1062963875027648652) (lf 8412634134196832010298) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312604388730732592) (lf 140752723574840) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 792721501521838112) (lf 14564139161)) (node (lf 66524279136309) (lf 113257751363628) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106587159) (lf 8412697195586731589710) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 1153011673955860492) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3260709) (lf 1153022669206519822) (lf 1597579)) (node (lf 10805829777) (lf 125351842578439) (lf 1153035864956862502) (lf 10805829777)) (node (lf 4228358201) (lf 1035923579323858990) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280644) (lf 140754333827084) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 1153024868632461332) (lf 7453250302387237781643)) (node (lf 1400875) (lf 86868935229470) (lf 140749837140024) (lf 1400875)) (node (lf 14027399367) (lf 9372080995515052818484) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 1022418281489170468) (lf 1958059) (lf 1958059))) (node (node (lf 12013756563) (lf 86870479208478) (lf 8560262110191096102934) (lf 12013756563)) (node (lf 11879694504) (lf 95665565057068) (lf 11879694504) (lf 11879694504)) (node (lf 936862535504150670) (lf 9298122885732774887482) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056439) (lf 1022425980218163268) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 8926462006) (lf 855771896305139744) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 1035953265466703916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 8412697199984778100822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 7674692288364302270476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3309873) (lf 1153049057485979662) (lf 319495)) (node (lf 88253503491431971867082756) (lf 9060679792) (lf 1153024870511509552) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 1135006070465806388) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1044959917650018318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370723245044590043142) (lf 3408241) (lf 5903651740395191353366) (lf 81605370723245044590043142)) (node (lf 33538393350157) (lf 8412634118803669221406) (lf 1153049060572987452) (lf 33538393350157)) (node (lf 13758980291) (lf 113257214492726) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1022425978204897318) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 119852807585799) (lf 8560081968405024210970) (lf 1237015)) (node (lf 837768498751226002) (lf 112155286749228) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791199944) (lf 1135009369001164858) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566517) (lf 17180680284) (lf 8389566517) (lf 8389566517))) (node (node (lf 87971266199692) (lf 981896877879017548) (lf 972865486616985632) (lf 87971266199692)) (node (lf 9224218816401005428890) (lf 6862999539014284247086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 137453652033690) (lf 8486529214475047567450) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105598) (lf 5903624714399380570126) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1187975) (lf 3522875) (lf 6789122476433113088020) (lf 1187975)) (node (lf 88858040197222780681601030) (lf 963857187447603230) (lf 8560226095687728234544) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 918833288083767348) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243881) (lf 1022407285433204758) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957263) (lf 3539321) (lf 7674584207470803320854) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 8486466131094915432478) (lf 8560226107782356140102) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 125351842578486) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 1044959919931719728) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 927837189676056622) (lf 7305649331493499338784) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 1135009369000722476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 1026932872743518284) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 6493929530858903093260) (lf 7986798647) (lf 7986798647))) (node (node (lf 17044242358287) (lf 113258624122958) (lf 7674674287159932289060) (lf 17044242358287)) (node (lf 16980091061) (lf 7896044228741662457902) (lf 16980091061) (lf 16980091061)) (node (lf 647199) (lf 9298194966416557129828) (lf 647199) (lf 647199)) (node (lf 3293449) (lf 7010456380421731205134) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 7674593210272011567118) (lf 548899)) (node (lf 720663361889681550) (lf 1035947770123173978) (lf 7674674288259443916838) (lf 720663361889681550)) (node (lf 69823216672815) (lf 963865985285799982) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241787937) (lf 1022407284762116108) (lf 6241787937) (lf 6241787937))) (node (node (lf 1812062219) (lf 3342663) (lf 7305703368091958116372) (lf 1812062219)) (node (lf 7046897705) (lf 7896017198347805163550) (lf 8560172056890246201400) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 8486529193584326639668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 1022418281220735008) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 810734797835190279) (lf 8560136009401529499670) (lf 1812111379)) (node (lf 1450033) (lf 1144001175227400222) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 7896134307331279798330) (lf 5436465167) (lf 5436465167)) (node (lf 1007735) (lf 1022424880169648188) (lf 1007735) (lf 1007735))) (node (node (lf 10404224882845061103626) (lf 98964099989511) (lf 7010591498306157215776) (lf 10404224882845061103626)) (node (lf 8120639541) (lf 1026938369496236076) (lf 8120639541) (lf 8120639541)) (node (lf 5839151175) (lf 9371927887421373104206) (lf 5839151175) (lf 5839151175)) (node (lf 14020088513050675347548) (lf 6789194529629104635916) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 8560145012202737745934) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1135032458745249799) (lf 6936804530807277813808) (lf 2886000675)) (node (lf 4228325409) (lf 1144009971320356910) (lf 4228325409) (lf 4228325409)) (node (lf 130307766132901) (lf 1022405085873045518) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 7674728321559367811092) (lf 81000834017446539126980612)) (node (lf 3020251147) (lf 7600896314765679738910) (lf 1153025970828460092) (lf 3020251147)) (node (lf 14564270277) (lf 1026922976333217846) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 1022425978070679588) (lf 2056363) (lf 2056363))) (node (node (lf 10182836929063844724740) (lf 1144001175697211422) (lf 1153049058022850582) (lf 10182836929063844724740)) (node (lf 11879645328) (lf 837768490630152236) (lf 11879645328) (lf 11879645328)) (node (lf 1071970524325265550) (lf 981886981401952314) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 1022435875957178438) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868947) (lf 139647037456438) (lf 7674728328156437577760) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 1144039658134208556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901719) (lf 9371927891819419615318) (lf 8120901719) (lf 8120901719)) (node (lf 141304358953199) (lf 1153025967607234572) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1368199) (lf 3473717) (lf 6789077440436839301140) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 139647037456496) (lf 8560145030894435418160) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 8043618184630142189620) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022407285298987028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198713999) (lf 3539313) (lf 7674539171474529533974) (lf 113811198713999)) (node (lf 90673421238059478307651620) (lf 9298077834343338311710) (lf 972881979291402302) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 981902372551442486) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 124805710577702) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517546404981246148614) (lf 7516553223) (lf 1153022670011826202) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 125351036895276) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791167120) (lf 8412643151291691417676) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549813) (lf 6493893502061884063756) (lf 16980549813) (lf 16980549813))) (node (node (lf 103364831641740) (lf 112159246647372) (lf 140748226527264) (lf 103364831641740)) (node (lf 4094124077) (lf 810743598491795502) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 9371972930014716657754) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 1153002877996924942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187973) (lf 3375425) (lf 7969714097152671875092) (lf 1187973)) (node (lf 127005338427555) (lf 86868935147550) (lf 1153040263674527792) (lf 127005338427555)) (node (lf 1630279) (lf 8043708256622689763380) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1022431474689376278) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 3391869) (lf 7674593214670058078230) (lf 3288604689)) (node (lf 97318524510351) (lf 8412697169198452523038) (lf 1044943972181180486) (lf 97318524510351)) (node (lf 114912724082885) (lf 126451354222646) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 1022421581366280248) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 1035923580733145134) (lf 1153011675298037792) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 981896874993221676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14161584277) (lf 1035940072535146572) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 1153003977374351372) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595983) (lf 1144027564110495822) (lf 7674692301558441803812) (lf 2080595983)) (node (lf 4228341807) (lf 837765195719196718) (lf 4228341807) (lf 4228341807)) (node (lf 6107619359) (lf 1144039658134372452) (lf 6107619359) (lf 6107619359)) (node (lf 3244301) (lf 1153006176531857422) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 7674638246268285353998) (lf 1335429)) (node (lf 855771350710796430) (lf 119855828107354) (lf 8560136018197622521894) (lf 855771350710796430)) (node (lf 140200551866543) (lf 981880383795314734) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 1022420478901846028) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3490125) (lf 8560081965106489327636) (lf 10403029131)) (node (lf 15637749927) (lf 9371756724247253647390) (lf 7969930289725995352120) (lf 15637749927)) (node (lf 5973286983) (lf 9371972909123995729972) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1022425977802244128) (lf 1958125) (lf 1958125))) (node (node (lf 5570256915) (lf 837756401035460638) (lf 1153025968278323222) (lf 5570256915)) (node (lf 3288719377) (lf 837765192095219756) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 927843785336537146) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 1044959920737026108) (lf 811059) (lf 811059))) (node (node (lf 10671579283) (lf 1144013269854748679) (lf 8560118000500578123808) (lf 10671579283)) (node (lf 12416614568) (lf 1135024762163740716) (lf 12416614568) (lf 12416614568)) (node (lf 135804250415303) (lf 1035941172046774350) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852565098911132447113276) (lf 7969786150348663422988) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 303109) (lf 3375405) (lf 7969930266636251168782) (lf 303109)) (node (lf 11476983971) (lf 126451354222599) (lf 7969822198936891752496) (lf 11476983971)) (node (lf 4094042145) (lf 918833285130797108) (lf 4094042145) (lf 4094042145)) (node (lf 8707908163813707907236) (lf 1022418280012775438) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13758472331) (lf 3309929) (lf 936830092528189460) (lf 13758472331)) (node (lf 11745452171) (lf 8486340030305348829214) (lf 8560181066288524214332) (lf 11745452171)) (node (lf 15638143177) (lf 1135009369000722486) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 1044959919126413348) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243022086067363844) (lf 98964972404780) (lf 720660608948895770) (lf 1243022086067363844)) (node (lf 3959873587) (lf 981883680853491756) (lf 3959873587) (lf 3959873587)) (node (lf 7583965263) (lf 1026922977138868282) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 124808529150032) (lf 1859763) (lf 1859763))) (node (node (lf 12684894363) (lf 1026922978548154426) (lf 7969885240535582031904) (lf 12684894363)) (node (lf 103916399648939) (lf 1144040757645852716) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311374549144) (lf 1035945569556414550) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106302) (lf 8560226075896518934540) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335879) (lf 3424567) (lf 8559964871516177481748) (lf 335879)) (node (lf 125906229469349) (lf 1144052852743716988) (lf 882802290162434096) (lf 125906229469349)) (node (lf 11953832472922519257092) (lf 837768494790950964) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 1022424877485293588) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113811198828687) (lf 3473779) (lf 6789122477532624715798) (lf 113811198828687)) (node (lf 1433647) (lf 8412643126002923978782) (lf 1153049060707205182) (lf 1433647)) (node (lf 8043708269824413548682) (lf 117655797940278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523751535) (lf 1022418282294476848) (lf 8523751535) (lf 8523751535))) (node (node (lf 7895918115861830975622) (lf 138547391594540) (lf 1153030366593335322) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 918836583665713196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 8486466156383682871372) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121435) (lf 1144026464464650316) (lf 6789194542823244169252) (lf 34636831121435)) (node (lf 68723570860077) (lf 981880382318624814) (lf 68723570860077) (lf 68723570860077)) (node (lf 745559) (lf 9371981937213971415130) (lf 745559) (lf 745559)) (node (lf 3416479) (lf 6493929531958414721038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 3522881) (lf 7231862348601457147924) (lf 1253521)) (node (lf 1035923583082487942) (lf 6641611579735509680158) (lf 7010609525898806263864) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 9298086853637220974644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659657) (lf 1022407285701640218) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805715087) (lf 3539325) (lf 7674638250666331865110) (lf 10805715087)) (node (lf 131404458762415) (lf 9371927861033094037534) (lf 8560262142076933308496) (lf 131404458762415)) (node (lf 114912724033677) (lf 8053981238) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 972878681226281016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780631) (lf 1135002772535476270) (lf 1153012774809681952) (lf 10805780631)) (node (lf 31339772698647) (lf 112158239719468) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 9372081008709192351820) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466033208) (lf 6789122472035066576908) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228112407) (lf 1026938371845161046) (lf 8560226089090658467876) (lf 4228112407)) (node (lf 4228309023) (lf 7600977388355065577518) (lf 4228309023) (lf 4228309023)) (node (lf 8523538511) (lf 1135033558257041510) (lf 8523538511) (lf 8523538511)) (node (lf 3211535) (lf 7010483402019495477262) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 1153009475066789902) (lf 155655)) (node (lf 88521357582479) (lf 117656804851798) (lf 6789194543922755797030) (lf 88521357582479)) (node (lf 34638576148527) (lf 8412643134799017001006) (lf 34638576148527) (lf 34638576148527)) (node (lf 761937) (lf 1144052852273938552) (lf 761937) (lf 761937))) (node (node (lf 1646761) (lf 3293509) (lf 6494001592850987663380) (lf 1646761)) (node (lf 3825541159) (lf 8412499010814847860766) (lf 7305766438277950718008) (lf 3825541159)) (node (lf 127007486173379) (lf 9298122882434240004148) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 1022431474957811738) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940557) (lf 3473791) (lf 7305739397988488773654) (lf 14026940557)) (node (lf 105015105872015) (lf 1035914783230836766) (lf 1044953867785830488) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 1144052852273938486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 1044959920468590648) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877013) (lf 918833288956182580) (lf 7305703374689027883040) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 1026933971449659436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134154513055892) (lf 963883578008715342) (lf 134154513055892) (lf 134154513055892)) (node (lf 1007707) (lf 6493992581253686394892) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597575) (lf 3178789) (lf 7674674275065304383502) (lf 1597575)) (node (lf 270361) (lf 1035953267547095140) (lf 1153030367398641702) (lf 270361)) (node (lf 139650796044446) (lf 1026916380069101614) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 1022435872064864268) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3244383) (lf 1153022669609173012) (lf 13624270987)) (node (lf 15637815465) (lf 981871586225602590) (lf 8560262128882793775160) (lf 15637815465)) (node (lf 7047094345) (lf 1144013269855240244) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 140752723378208) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 1026907583170199559) (lf 936831192039817238) (lf 10403111059)) (node (lf 7583703057) (lf 1026916379263352876) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 8486466146488078221370) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 124807321190462) (lf 2007267) (lf 2007267))) (node (node (lf 14698111123) (lf 119855693643830) (lf 1153024869437767712) (lf 14698111123)) (node (lf 1531963) (lf 119854821228588) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 1144027563506401358) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975676) (lf 828739303424589836) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1613957) (lf 3359023) (lf 1153040261392826382) (lf 1613957)) (node (lf 55528894275619) (lf 1144040758115811430) (lf 7674692308155511570480) (lf 55528894275619)) (node (lf 1441185969377509408) (lf 1035926877187260468) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 1022431474152505358) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81604190059559036492267526) (lf 3539307) (lf 1044916484390486036) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 7600977379558972555294) (lf 1153040264479834172) (lf 24741897609229)) (node (lf 6107553867) (lf 1144026463994478646) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 1022420480646676518) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253525) (lf 113258757996588) (lf 6789194537325686030362) (lf 1253525)) (node (lf 12148170899) (lf 1135006070465789996) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 9298194943326812946490) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131109) (lf 1044959922616074328) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894357) (lf 1144016568860000314) (lf 936836689597956128) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 139646433427500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107586587) (lf 1144031961552912470) (lf 6107586587) (lf 6107586587)) (node (lf 17249059068) (lf 140746884349964) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 598041) (lf 3391803) (lf 1153006176934510612) (lf 598041)) (node (lf 1026919682362613892) (lf 837756396002181150) (lf 1153030368069730352) (lf 1026919682362613892)) (node (lf 125907840311491) (lf 8043699249423435006004) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1130531059751780372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140973581) (lf 3424633) (lf 720658409925640214) (lf 1140973581)) (node (lf 34637904994319) (lf 9371873817837565493278) (lf 1153049061109858372) (lf 34637904994319)) (node (lf 51132727140421) (lf 119854821228598) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 936845487771353136) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 95666571755566) (lf 6493992592248802672672) (lf 1677910037)) (node (lf 103916265447573) (lf 1035930175722176556) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 981896876469731404) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 8559955859918876213260) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121423) (lf 1035941173053407310) (lf 6936804524210208047140) (lf 34636831121423)) (node (lf 12685107381) (lf 1144009971319881774) (lf 12685107381) (lf 12685107381)) (node (lf 1040471) (lf 1144034160576233562) (lf 1040471) (lf 1040471)) (node (lf 3211529) (lf 1153003977508569102) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 1153011674090078222) (lf 286731)) (node (lf 105014032031895) (lf 1144031962157006934) (lf 8560081975002093977638) (lf 105014032031895)) (node (lf 69823216705583) (lf 9298086850338686091310) (lf 69823216705583) (lf 69823216705583)) (node (lf 663585) (lf 1022399588180606988) (lf 663585) (lf 663585))) (node (node (lf 1812045835) (lf 3227975) (lf 1153012774004375572) (lf 1812045835)) (node (lf 7046766629) (lf 6862999530218191224862) (lf 8560145035292481929272) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 981883682330198068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1022407286104293408) (lf 893027) (lf 893027))) (node (node (lf 7674638256168252850316) (lf 86864371630087) (lf 8560117995003019984918) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 1134993975838375966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 8486421110491804434490) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 140749837393976) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 1026919677798285319) (lf 8560081971703559094304) (lf 1269787)) (node (lf 3825655849) (lf 1135020364117164076) (lf 3825655849) (lf 3825655849)) (node (lf 5973401671) (lf 981897975981359182) (lf 5973401671) (lf 5973401671)) (node (lf 2056411) (lf 6494001588452941152268) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335443) (lf 3309861) (lf 7674692289463813898254) (lf 1335443)) (node (lf 88521290481808) (lf 125353252028516) (lf 1153040263003439142) (lf 88521290481808)) (node (lf 4228358193) (lf 1035923579860729902) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 1022398488803180558) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3424613) (lf 855765299235373076) (lf 1155085)) (node (lf 3154485291) (lf 86869472100382) (lf 1153049060304551992) (lf 3154485291)) (node (lf 14564270279) (lf 927843783054671926) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1022420480512458788) (lf 1859787) (lf 1859787))) (node (node (lf 14161240211) (lf 86870345056286) (lf 1153040261929697302) (lf 14161240211)) (node (lf 97318457376912) (lf 1135002771930857516) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781587041621250719886) (lf 8412697184591615311930) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 124807723843652) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 8053506055) (lf 8560145022098342395936) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 125351842578476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270018969750) (lf 981902374027870294) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800639) (lf 8560136003903971360780) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 581639) (lf 3375413) (lf 5682272796012252938260) (lf 581639)) (node (lf 88255274378863047984037892) (lf 138547391594608) (lf 7674701315354766327856) (lf 88255274378863047984037892)) (node (lf 5570601027) (lf 1144013269854765108) (lf 5570601027) (lf 5570601027)) (node (lf 135805726957799) (lf 140752723230734) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723245044522893318) (lf 3441009) (lf 6493947550754970746902) (lf 81605370723245044522893318)) (node (lf 33538124849165) (lf 8486421095098641645598) (lf 7969930293024530235454) (lf 33538124849165)) (node (lf 14698520779) (lf 113257751363638) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 936839988602601510) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447049751) (lf 125353251864620) (lf 1153018271965249562) (lf 47832447049751)) (node (lf 1482805) (lf 113254932594732) (lf 1482805) (lf 1482805)) (node (lf 941365585509941392) (lf 1144016568390123578) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 17181728860) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364831690900) (lf 981896878013235276) (lf 8560262115688654241824) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 8043591159733843034158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137453651968154) (lf 1026940569324912730) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105596) (lf 6493920524759159963662) (lf 2105596) (lf 2105596)))) (node (node (node (lf 1253511) (lf 3211583) (lf 7010483405318030360596) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 981871586225520670) (lf 1153035865627951152) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 9298077846437966217268) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 1022408384944848918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 3187075) (lf 8560027923010472411158) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 963857189192777758) (lf 1153035867104346182) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 125352379449398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 140752723509296) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 7674584212968361459744) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 1144016568389681196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1026932873280389196) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 7305586270103599759372) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636696870935) (lf 113257751363591) (lf 828752497564123172) (lf 34636696870935)) (node (lf 138551150198964) (lf 8043618181331607306286) (lf 138551150198964) (lf 138551150198964)) (node (lf 1040415) (lf 9371981942711529554020) (lf 1040415) (lf 1040415)) (node (lf 3326217) (lf 7231817309306648477710) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 1153012773601722382) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 119855693824090) (lf 828753597075750950) (lf 855771900802187414)) (node (lf 69823216672799) (lf 963865985822670894) (lf 69823216672799) (lf 69823216672799)) (node (lf 5973352481) (lf 1022408384273760268) (lf 5973352481) (lf 5973352481))) (node (node (lf 2885902347) (lf 3391821) (lf 7674638249566820237332) (lf 2885902347)) (node (lf 11342766245) (lf 8412526032412612132894) (lf 1153029269094957112) (lf 11342766245)) (node (lf 1646665) (lf 1026919678603984948) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1022420480244023328) (lf 811051) (lf 811051))) (node (node (lf 5570207763) (lf 86865042718725) (lf 1153024868766679062) (lf 5570207763)) (node (lf 3288719405) (lf 9372080983420424912926) (lf 3288719405) (lf 3288719405)) (node (lf 5302214671) (lf 8043708259921224646714) (lf 5302214671) (lf 5302214671)) (node (lf 974947) (lf 1022425979681292348) (lf 974947) (lf 974947))) (node (node (lf 10404368998033136959498) (lf 98965107179572) (lf 7674674284960909033504) (lf 10404368998033136959498)) (node (lf 66524279119897) (lf 1035945568885194796) (lf 66524279119897) (lf 66524279119897)) (node (lf 5839151127) (lf 1026933972792016974) (lf 5839151127) (lf 5839151127)) (node (lf 14020088513050675347516) (lf 6936768482219049484300) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1153025967741452302) (lf 1089541)) (node (lf 11208532131) (lf 1135032459483644004) (lf 7010591507102250238000) (lf 11208532131)) (node (lf 4228259873) (lf 1144009971320422446) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 1022407284896333838) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887797121270128132100) (lf 3424615) (lf 7969885233938512265236) (lf 9887797121270128132100)) (node (lf 3959808043) (lf 7896044219945569435678) (lf 7674728343549600366652) (lf 3959808043)) (node (lf 15638012101) (lf 1035930175722176566) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 936838889090973732) (lf 1663147) (lf 1663147))) (node (node (lf 1243006692703223812) (lf 1144001175831429150) (lf 6493974574551758274586) (lf 1243006692703223812)) (node (lf 1466419) (lf 918833285130780716) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9298140900131284402234) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 124807858061382) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 918836587491065914) (lf 8560172043696106668064) (lf 8043618172539877081226)) (node (lf 105016045559987) (lf 126451354222636) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691900403601495359512) (lf 1026938370301657174) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358953151) (lf 1153029266142167052) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1630343) (lf 3522869) (lf 7674521155976508391444) (lf 1630343)) (node (lf 99517145063587) (lf 138547391594616) (lf 1153025970023153712) (lf 99517145063587)) (node (lf 14161600707) (lf 8412553066105004310580) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1022408384810631188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96217938911371) (lf 3359091) (lf 8559982887014198624278) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 9371864810638310735902) (lf 1153040264614051902) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 1026938369496236086) (lf 13893197963) (lf 13893197963)) (node (lf 138554371768524) (lf 1044959919260631078) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 84023517546408279848181766) (lf 9060614188) (lf 7674692296060883664922) (lf 84023517546408279848181766)) (node (lf 33538661720085) (lf 7516635180) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912656949392) (lf 927853681478058060) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007269) (lf 7674485122781442850828) (lf 2007269) (lf 2007269))) (node (node (lf 1302559) (lf 112159112495180) (lf 1153049058693939232) (lf 1302559)) (node (lf 8389107771) (lf 9371756733043346669614) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 1035947768579670106) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 5682272792713718054926) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253509) (lf 3408193) (lf 720657310414012436) (lf 1253509)) (node (lf 783718705347707014) (lf 86869472018462) (lf 1044931877553274928) (lf 783718705347707014)) (node (lf 56630687948871) (lf 8486430114392524308532) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 1022435872735952918) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 3416479) (lf 1153012774138593302) (lf 5436088337)) (node (lf 105015240155303) (lf 981871587702292510) (lf 140750776664134) (lf 105015240155303)) (node (lf 114912724082829) (lf 126451891093558) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 1022425979412856888) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 95666438012974) (lf 6494001599448057430048) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 1026932871938015276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449541) (lf 112158240014412) (lf 16443449541) (lf 16443449541)) (node (lf 66527500640313) (lf 6493947545257412608012) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228112411) (lf 981902375437156438) (lf 1153024869706203172) (lf 4228112411)) (node (lf 4228341791) (lf 837765196256067630) (lf 4228341791) (lf 4228341791)) (node (lf 8523571279) (lf 126451891175526) (lf 8523571279) (lf 8523571279)) (node (lf 3260685) (lf 6125039686479826386958) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 7969786151448175050766) (lf 1597573)) (node (lf 1318945) (lf 1135026961791287386) (lf 1153024869840420902) (lf 1318945)) (node (lf 140200551866527) (lf 981880384332185646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876195) (lf 1022421578413490188) (lf 1876195) (lf 1876195))) (node (node (lf 11476770955) (lf 3457359) (lf 1153018271562596372) (lf 11476770955)) (node (lf 11879653541) (lf 837756396002263070) (lf 936849883737489464) (lf 11879653541)) (node (lf 7047028807) (lf 1035926878395613236) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1022431475360464928) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 963857190602063902) (lf 7674728322658879438870) (lf 10134659219)) (node (lf 7583703087) (lf 918829986595848236) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 927843785873408058) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 140752723607612) (lf 679987) (lf 679987))) (node (node (lf 10671579275) (lf 1144013270459334708) (lf 1153022670414479392) (lf 10671579275)) (node (lf 12416614552) (lf 1144031961552699436) (lf 12416614552) (lf 12416614552)) (node (lf 119311441649815) (lf 9298194954321929224270) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 792710506405560332) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 565253) (lf 3391789) (lf 936826793993306126) (lf 565253)) (node (lf 12013854883) (lf 126452763656294) (lf 828759094633889840) (lf 12013854883)) (node (lf 3825606689) (lf 927840484519755828) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 1022420479036063758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758505101) (lf 3359083) (lf 8560226080294565445652) (lf 13758505101)) (node (lf 12550758563) (lf 837756399626174494) (lf 1153030368875036732) (lf 12550758563)) (node (lf 1663051) (lf 1144016568389681206) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 140752723410980) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268876947) (lf 102263507337260) (lf 1153009475872096282) (lf 10268876947)) (node (lf 3959840803) (lf 1026919677798285356) (lf 3959840803) (lf 3959840803)) (node (lf 7583965261) (lf 9298185936127558189114) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 1044959922079203408) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 102263507779642) (lf 891800693324169248) (lf 10403094669)) (node (lf 103916399648923) (lf 8053981228) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1035945570093285462) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619838) (lf 1153035863212032012) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 598023) (lf 3473719) (lf 1153003977911222292) (lf 598023)) (node (lf 810740302977712260) (lf 1144052852877934716) (lf 8560172052492199690288) (lf 810740302977712260)) (node (lf 11953940559313576148996) (lf 9297996781644673400884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 1022425976996937748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6420178585566483398790) (lf 3539315) (lf 7010483406417541988374) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 8486430102297896402974) (lf 8560226106682844512324) (lf 26941189349415)) (node (lf 1679437) (lf 1135024762163740726) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1022420481317765168) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 139646903238700) (lf 7969930273233320935450) (lf 963853893275631750)) (node (lf 103916265447603) (lf 927843783054671916) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761491) (lf 963882477960216652) (lf 1761491) (lf 1761491)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846491) (lf 1144026464598868044) (lf 7305703376888051138596) (lf 2214846491)) (node (lf 4094074925) (lf 1026916379263418414) (lf 4094074925) (lf 4094074925)) (node (lf 745551) (lf 119854821408858) (lf 745551) (lf 745551)) (node (lf 3514795) (lf 6789077437138304417806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 3547567) (lf 7674584206371291693076) (lf 1384593)) (node (lf 1035923583015338118) (lf 783713200205316126) (lf 7674692312553558081592) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 8043744285419708792884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659625) (lf 1022408385213284378) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456911) (lf 3359103) (lf 7969786155846221561878) (lf 11879456911)) (node (lf 131403519221903) (lf 8486529181489698734110) (lf 1153040265822011472) (lf 131403519221903)) (node (lf 130306155323533) (lf 138546787516470) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695729) (lf 1022435875017654328) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12416393367) (lf 1144009971790233646) (lf 6789194540624220913696) (lf 12416393367)) (node (lf 34638307581975) (lf 1135019264605519916) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915823812) (lf 8043744299713359953998) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543862660726840) (lf 7010483400919983849484) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228112399) (lf 1035945571099918422) (lf 1153035864822644772) (lf 4228112399)) (node (lf 8523341879) (lf 7896125293534955274286) (lf 8523341879) (lf 8523341879)) (node (lf 5839118367) (lf 1144040757646000230) (lf 5839118367) (lf 5839118367)) (node (lf 3244303) (lf 7674566188674247294990) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 6493992582353198022670) (lf 286727)) (node (lf 105014166282391) (lf 1135024762768031830) (lf 6936768496512700645414) (lf 105014166282391)) (node (lf 34638576148511) (lf 8486430111093989425198) (lf 34638576148511) (lf 34638576148511)) (node (lf 761889) (lf 127558583541864) (lf 761889) (lf 761889))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 7674593213570546450452) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 783713204097630238) (lf 7674701319752812838968) (lf 7046766631)) (node (lf 127008023044291) (lf 9371909858729212428340) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108541313192) (lf 124804905271322) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11879587985) (lf 3539327) (lf 7674674279463350894614) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 1035914783767707678) (lf 140751984623704) (lf 7010555477762724118670)) (node (lf 1062963875027697804) (lf 7600977394952135344186) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510795824) (lf 1130531062167699512) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 927840488210939956) (lf 7674638256163890004000) (lf 12416458905)) (node (lf 1515577) (lf 1035941170838618156) (lf 1515577) (lf 1515577)) (node (lf 134154915709076) (lf 9298122896727891165262) (lf 134154915709076) (lf 134154915709076)) (node (lf 1007675) (lf 7231862344203410636812) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204363) (lf 3195173) (lf 828740402936217614) (lf 1204363)) (node (lf 270353) (lf 1035953267681312868) (lf 936839988132839462) (lf 270353)) (node (lf 1144019321196232862) (lf 1026916380605972526) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 124803965747212) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476885643) (lf 3318163) (lf 7674692292762348781588) (lf 11476885643)) (node (lf 15637881001) (lf 1026907583170396190) (lf 1153040264211398712) (lf 15637881001)) (node (lf 7047159881) (lf 1135006070466347060) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 140754333990944) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 1035914784640122910) (lf 8560226081394077073430) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 1035923578652311596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405532684431) (lf 963872582355566650) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 1044959920871243838) (lf 2007251) (lf 2007251))) (node (node (lf 12550627467) (lf 125353251864630) (lf 7674701306558673305632) (lf 12550627467)) (node (lf 34638710399003) (lf 1135026961187029036) (lf 34638710399003) (lf 34638710399003)) (node (lf 972895731106496662) (lf 1144027563506466894) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609606910140) (lf 8560117989505461846028) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 122887) (lf 3408175) (lf 1044913185855602702) (lf 122887)) (node (lf 55528894308389) (lf 1144040758250029158) (lf 846773493143404592) (lf 55528894308389)) (node (lf 1441184869865881632) (lf 98963563135028) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108203214782563847118798918) (lf 1022435872199081998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370651179753903570950) (lf 3285391) (lf 140747421220884) (lf 81605370651179753903570950)) (node (lf 33538393350181) (lf 7896125284738862252062) (lf 1044938474623041596) (lf 33538393350181)) (node (lf 5302214667) (lf 981897974504865846) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 1022421580158320678) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957909) (lf 119852807585797) (lf 7231916395095520575514) (lf 12147957909)) (node (lf 12550824099) (lf 1144013269854748716) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 9371981919621785370682) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131061) (lf 140752723837016) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894349) (lf 1144016568994218042) (lf 8560226086891635212320) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 1144052852273938476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 1135024762164019286) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249059068) (lf 1153049057351761932) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 598057) (lf 3440955) (lf 6051252713483388846100) (lf 598057)) (node (lf 1368103) (lf 918821190502809630) (lf 7969930285327948841008) (lf 1368103)) (node (lf 15369543875) (lf 8412634130898297126964) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 1022401787874983958) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731791) (lf 3449251) (lf 8560009908611962896406) (lf 2214731791)) (node (lf 34637770743823) (lf 8043744273325080887326) (lf 7969930297422576746566) (lf 34637770743823)) (node (lf 44535388872717) (lf 1144034160575987766) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 1022435874480783408) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 837765197128482862) (lf 6789140497428692369440) (lf 2214797335)) (node (lf 101716973625493) (lf 102262098051116) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 9371927886321861476428) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 1153002877862707212) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846479) (lf 113258624057422) (lf 7010591500505180471332) (lf 2214846479)) (node (lf 139100906021045) (lf 7527109347266800336942) (lf 139100906021045) (lf 139100906021045)) (node (lf 712735) (lf 9372081016405773746266) (lf 712735) (lf 712735)) (node (lf 3227913) (lf 5903651735997144842254) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 6936723447322287325198) (lf 548875)) (node (lf 105014032031887) (lf 1026940570734198874) (lf 1153018272770555942) (lf 105014032031887)) (node (lf 69823216705567) (lf 8043744282121173909550) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241853521) (lf 1022401787203895308) (lf 6241853521) (lf 6241853521))) (node (node (lf 2885787659) (lf 3260743) (lf 6789194534027151147028) (lf 2885787659)) (node (lf 3825606697) (lf 7527082316872943042590) (lf 1153025970560024632) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 981883682867068980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 1022408385615937568) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 783713205506916382) (lf 1153022669743390742) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1144001175227334686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465223) (lf 918836586081779770) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 140754334187576) (lf 958563) (lf 958563))) (node (node (lf 50031738740763) (lf 98964972896308) (lf 1153018272367902752) (lf 50031738740763)) (node (lf 3825655833) (lf 1144027563506122796) (lf 3825655833) (lf 3825655833)) (node (lf 5973401623) (lf 981897976518230094) (lf 5973401623) (lf 5973401623)) (node (lf 2056379) (lf 7674593209172499939340) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597587) (lf 3162407) (lf 8560136005003482988558) (lf 1597587)) (node (lf 1335331) (lf 125352379449351) (lf 140748629180454) (lf 1335331)) (node (lf 4228358177) (lf 95665565597742) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076771388835266596) (lf 1022399588314824718) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 8560145015501272629268) (lf 9887652990688889487364)) (node (lf 3020251171) (lf 1134993975837900830) (lf 7674701321951836094524) (lf 3020251171)) (node (lf 15638012103) (lf 963872580610506806) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1022421580024102948) (lf 1859755) (lf 1859755))) (node (node (lf 7748434236364146507923) (lf 1134993975837704197) (lf 1044917583902113814) (lf 7748434236364146507923)) (node (lf 11879694480) (lf 1144009971319816236) (lf 11879694480) (lf 11879694480)) (node (lf 1071971074416656526) (lf 8486484160886587736122) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023635) (lf 140752723673156) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776331) (lf 138547391594550) (lf 1153025968949411872) (lf 102815008776331)) (node (lf 94905178124558541550600218) (lf 125352379449388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108003719927611542) (lf 981902374564741206) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523735103) (lf 1153024868095590412) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1171591) (lf 3391797) (lf 5903633724897170210836) (lf 1171591)) (node (lf 88255274414891845003001860) (lf 138547525812336) (lf 7969849220534656024624) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 7600896326860307644468) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 140754333843470) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 96217938927759) (lf 3457393) (lf 7010456384819777716246) (lf 96217938927759)) (node (lf 59926403915789) (lf 918821192918990878) (lf 936853182272372798) (lf 59926403915789)) (node (lf 13758980235) (lf 1135020364117164086) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 1022431475763118118) (lf 16980484325) (lf 16980484325))) (node (node (lf 84022336846697872777953286) (lf 125353386082348) (lf 7674674281662374150170) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 117653515976748) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 1144016568390189114) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549861) (lf 140753059471464) (lf 16980549861) (lf 16980549861))) (node (node (lf 103364831690892) (lf 1026932874152804428) (lf 1153040262600785952) (lf 103364831690892)) (node (lf 1548349) (lf 8412526041208705155118) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 1026940569861783642) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162371) (lf 7674512145478718750734) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3244351) (lf 7231844334202947633172) (lf 1384583)) (node (lf 88859811120682653817520134) (lf 1026907583170314270) (lf 972874282710007856) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 9371864822732938641460) (lf 15369609413) (lf 15369609413)) (node (lf 62129454227529) (lf 1022420479572934678) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3219847) (lf 7010510428015306260502) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 963857189729648670) (lf 8560262136579375169606) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 1135032458745249846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 140754334122032) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 981880385204600878) (lf 738678305993293856) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 927853678659469356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352197) (lf 9371972922318135263308) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 7674521151578461880332) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595991) (lf 113258758340686) (lf 8560118002699601379364) (lf 2080595991)) (node (lf 1564735) (lf 8412553062806469427246) (lf 1564735) (lf 1564735)) (node (lf 6107619407) (lf 1144039658134306916) (lf 6107619407) (lf 6107619407)) (node (lf 3178765) (lf 7305604285601620901902) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 6789194530728616263694) (lf 1138821)) (node (lf 855771900802187406) (lf 119855828041818) (lf 8560118003799113007142) (lf 855771900802187406)) (node (lf 96114251522628260181950494) (lf 9298122879135705120814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 1022413881831981068) (lf 1859683) (lf 1859683))) (node (node (lf 5033385995) (lf 3440973) (lf 7969786154746709934100) (lf 5033385995)) (node (lf 11879653543) (lf 810734801861902366) (lf 7969885253729721565240) (lf 11879653543)) (node (lf 4899528773) (lf 1026919679140855860) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1022421579755667488) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 86870344515614) (lf 7674701301061115166742) (lf 1812127763)) (node (lf 62125695688749) (lf 810743593928343596) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302181903) (lf 8412643141396086767674) (lf 5302181903) (lf 5302181903)) (node (lf 974899) (lf 1022431477239513148) (lf 974899) (lf 974899))) (node (node (lf 10404369013426501148690) (lf 1135006071070359604) (lf 7969822190140798730272) (lf 10404369013426501148690)) (node (lf 94300641405253634983526424) (lf 117655261069356) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5839052823) (lf 9298185947122674466894) (lf 5839052823) (lf 5839052823)) (node (lf 14020088513050675216444) (lf 7231916387398939181068) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 106501) (lf 3309863) (lf 1153029266276384782) (lf 106501)) (node (lf 11476967587) (lf 1144039658604183652) (lf 7231952435987167510576) (lf 11476967587)) (node (lf 4094107697) (lf 9372080992216517935150) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229124) (lf 1022408384407977998) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 8560181044298291658772) (lf 9887797121270329483268)) (node (lf 11745452195) (lf 8043618172535514284062) (lf 8560172059089269456956) (lf 11745452195)) (node (lf 14564335817) (lf 102262098051126) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 1022431475628900388) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182836929063844724740) (lf 95666437472300) (lf 7010483408616565243930) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 927840484519739436) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 9371927876426256826426) (lf 5436465229) (lf 5436465229)) (node (lf 2056371) (lf 1044959921408114758) (lf 2056371) (lf 2056371))) (node (node (lf 10805797013) (lf 927843786745823290) (lf 1153029267484344352) (lf 10805797013)) (node (lf 105016045559979) (lf 126451891093548) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384969) (lf 1026938370838528086) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887615) (lf 8560181039900245147660) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 139271) (lf 3359031) (lf 7969669061156398088212) (lf 139271)) (node (lf 125905424130211) (lf 139646903238776) (lf 7305793455477668479024) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 8486340042399976734772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1022418280415428628) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113810124955787) (lf 3391859) (lf 1153006177068728342) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 7896134291938117009438) (lf 1044939574134669374) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 1035945568885194806) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 140754334040102) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 8926461996) (lf 1153024869035114522) (lf 118208171532435)) (node (lf 64324987297813) (lf 8053506092) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 9298086866831360507980) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 8559928838321111941132) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454295) (lf 1135019265209892940) (lf 6789149506826970382372) (lf 18144022454295)) (node (lf 33539064504365) (lf 837765192095285294) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 1035947769116541018) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 5903633721598635327502) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384581) (lf 3440961) (lf 8560009907512451268628) (lf 1384581)) (node (lf 8486285992611741450374) (lf 1134993975837818910) (lf 140749300269104) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 927840486801653812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 124804636835862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 3441021) (lf 6789194535126662774806) (lf 5436219409)) (node (lf 97318524477583) (lf 981871588239163422) (lf 1153049061244076102) (lf 97318524477583)) (node (lf 112713566560397) (lf 1135033558256894006) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 936849884207251512) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 95666572230702) (lf 7674593220167616217120) (lf 5973155865)) (node (lf 34638441930791) (lf 1035940071326973996) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564237461) (lf 1144026463994773580) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466164312) (lf 6051252709085342334988) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636696838159) (lf 981902375571374166) (lf 7674701308757696561188) (lf 34636696838159)) (node (lf 8523341883) (lf 9297996778346138517550) (lf 8523341883) (lf 8523341883)) (node (lf 6107553823) (lf 1135033558256975974) (lf 6107553823) (lf 6107553823)) (node (lf 3293453) (lf 6493974567954688507918) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 792711605917188110) (lf 1138823)) (node (lf 2214846481) (lf 1135026961925505114) (lf 7674701309857208188966) (lf 2214846481)) (node (lf 140200551768223) (lf 9298140893534214635566) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892579) (lf 1022424876948422668) (lf 1892579) (lf 1892579))) (node (node (lf 13624254603) (lf 3178833) (lf 7674674278363839266836) (lf 13624254603)) (node (lf 12416524453) (lf 918821190502891550) (lf 8560226100085774745656) (lf 12416524453)) (node (lf 5436416069) (lf 9371981916323250487348) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1022435873407041568) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 981871589111578654) (lf 7674737329858134196246) (lf 10403094675)) (node (lf 7583703085) (lf 927837185984806956) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 9298086856935755857978) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 1022425979815510078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550660251) (lf 102263507337270) (lf 7010609512704666730528) (lf 12550660251)) (node (lf 101716906541208) (lf 1026940568519524396) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 9371981930616901648462) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653501) (lf 8560081960708442816524) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1155205) (lf 3440941) (lf 8560226076996030562318) (lf 1155205)) (node (lf 12013887651) (lf 126451891093511) (lf 8560118009296671146032) (lf 12013887651)) (node (lf 1441185969646010416) (lf 963869282075590708) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 1022421578547707918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918813498284261508) (lf 3391851) (lf 1153035863748902932) (lf 918813498284261508)) (node (lf 12550758539) (lf 837756400163045406) (lf 936852082760745020) (lf 12550758539)) (node (lf 5302231115) (lf 963882476215304246) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 140754334023716) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147925139) (lf 112159112134700) (lf 8560027925209495666714) (lf 12147925139)) (node (lf 3959840787) (lf 1035926877187244076) (lf 3959840787) (lf 3959840787)) (node (lf 62127843418129) (lf 9371972912422530613306) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056518695862450) (lf 140751447810128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684845205) (lf 102263507845178) (lf 8560181050895361425440) (lf 12684845205)) (node (lf 105015911276715) (lf 138546787516460) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869851) (lf 9298194958719975735382) (lf 6241869851) (lf 6241869851)) (node (lf 1153061709118554302) (lf 8560262104693537964044) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 204817) (lf 3522871) (lf 5903651739295679725588) (lf 204817)) (node (lf 1026913085091496068) (lf 783713199668428830) (lf 1153029268558086192) (lf 1026913085091496068)) (node (lf 11953940561512800755716) (lf 9371783757939645825076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 1022431474555158548) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7305631311597431685142) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 927828392173748254) (lf 1153035866970128452) (lf 26941189349391)) (node (lf 44535388921869) (lf 1026940568519524406) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 1022421580829409328) (lf 7584210991) (lf 7584210991))) (node (node (lf 963857191877664902) (lf 139647037456428) (lf 8560226083593100328986) (lf 963857191877664902)) (node (lf 103915996995749) (lf 963872580610506796) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794259) (lf 963882478497087564) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022421519) (lf 963883579015348302) (lf 7674638258362913259556) (lf 18144022421519)) (node (lf 8389107765) (lf 1035923578652377134) (lf 8389107765) (lf 8389107765)) (node (lf 1040475) (lf 1135026961187209306) (lf 1040475) (lf 1040475)) (node (lf 3547567) (lf 7010438366023221690382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3195205) (lf 7969732111551181389844) (lf 1646737)) (node (lf 1384489) (lf 6862972508620426952734) (lf 846777891189915704) (lf 1384489)) (node (lf 118211393167559) (lf 8412679166894570913844) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542600) (lf 1022421579353014298) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940559) (lf 3383707) (lf 792716003963699222) (lf 14026940559)) (node (lf 105015105904807) (lf 1026907583976079390) (lf 1044949469739319376) (lf 105015105904807)) (node (lf 130305886822541) (lf 139646433361974) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 101161714286648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563877015) (lf 1144009971924451374) (lf 6936768493214165762080) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 1144026463994478636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118761350267028) (lf 8412679181188222074958) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496542763149099064) (lf 7674566187574735667212) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357615255) (lf 117656670568534) (lf 1044925280483508260) (lf 88521357615255)) (node (lf 4228243487) (lf 918829989012013102) (lf 4228243487) (lf 4228243487)) (node (lf 8523472927) (lf 9372081023002843512934) (lf 8523472927) (lf 8523472927)) (node (lf 3260687) (lf 7969714093854136991758) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p37346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c2e45403a8065036647855f0d421a7c2e4540b8aa223c2a04c78707e24e8a38ec78707ea063c98e83ad0d2e1c729d3c7870d724e9c3cc5403a8061f340d98c5b0da61e7c6508c6b16860f4c29e831f257e491ca03c10b0aaa50160428332a80717542e98ca70da631aa98ec3f52639500607e80dea7ff1ab439c85cea7fb05341c253fb88c600ca9fcc6630e094fde34093f585460e8a9f9c4c90a014fc625a8086a7df1eac9f6c3e90f1e1d443e587a4903b23b440e538ba71601a2986c78f0d6a0af415f930ca7d70a843434861914e21829f4c78f08361efa3f0c7e1107523064608698a78b1dc43dc45d18f1e1cf41a38349278a1742479c78f0b961cf41e647db8fb623ca9f3c5390e0d4f963c782b908361bd43e0873107994f6e06d852ea7ab11bc28053d38e521cf42c053c78f1e0ae420d86f5078a1cc43e048a391fe228a9d0c7510f494e5e2e98c6aa72323cc47a8874a69704940b053278ea21602877c5610ac600ca208c78f083a1f020d9d327057e0af435a878f132a26440d98c8f03564c320d9c1b3195217c464185f518f24c9c5a182b917a60c5420086e90f061abc35582ab18921da49ea939083674c9c355878f0366323c208841d27c110463e08771065f176c641432b865e01f419541b3a64e0ae45e982bf057a1ad4355878f132a264498683c3036206cc3e08a990ee21dbc62481611906327413e814d082209a487753278f1e4c9c65493d319064f6c9a58c8f278e134c1a38c790bfa2a6420e93a0a6974d2c9e98c83264e32a43c79396a7b74d2c9e98c83264e32a43c793db191e4e5e2f98a99083a1f043989396a7b71e3c9f2934b27a6320c9938ca90f1e1cbc3e0841d0bce2a629a5d3d319064c9c654878f0d521bcc63c85ef0bfa323c54c81b1083a4d2c1e653d38f1e4f6c647856527a61aa49f2c1ab0ba14f4e9ed8c8f264e32a43b8878f0f824f8c9e98c78a7c7159499dc78f26754f6e9ed93e18bc22a629efc0c10a5d4f6e9938ca90ee21e3c20e87c10d521bcc63c85ad0bba323a2d6c78f03624c922d3c5ad0e5e169a209c6e90f061da420987b0a64f4f6c99353dd89aa134401953db833e17b454c53d9a7521d963c187650dc21ec2325c61b0c954f56133826927aa3272993c78f0bd217942ef8c79191e4c9c64153d78c3e1bbc9eac4890ee6197a9e3c4d318f2135c26c86b50f1e26544c893c700660d241e693d38bd217ac654841d15314f4620d87baa79f0a6c14a8638a79b187c3118276a7971f8445e8698917f1a6417588bf11ea211a9e4c4d927894f1e05481b3278b135c01947a38f961e8a265c4cf099600ca9e1c31f0e094f063318648a77f18843118032a7771b4c3688ca72776325a44cc8d111314ef60d681af00654eee3a48794a77323cc47a88caa76f4c5c46453b58db64ece3c187b0a7630c7c3835391a7221ec29d7c61d0e9e1b3c31c53ad847a09f29d5c0db0572106418653a9a72623f29d3c3db168522d647388b4a74b0ab418b82ea873b0e7434c5391a7220baa9d1c33b07550ece15a833b07654e860d883cca73f14d4381539d8ea21e829cdc18b07454e6615a831d05d54e5e0cf83cca72b228c9c9c8ff11e121264688848a72321244688904a71f09d43788278a71b014c13a86f126ad4e2e46387e8a713113c2465387808a027c27b80be86eb010c14a823504c10dae1b5872906e90666029829705ea09d20cbc5650b95048e0cc800b032d048609181210e7d4e161a083c4a7071cc439e85a4a7034e048be829323194e0614782912335195630f86550d6d4dfe11a825ea6fb1d641b7537b80aa114c264848aa6e74dcc8da849f238d46c68d88499092e46ca8d8d1b9093e46c29bcce9b09323a729bbd377237e125c8da5377893a12848d8537585fe0f0c11d82c0a6e7129425091b2a6e31bbc26486b6a6df0a0c1489178a6d3014c9b4536d80a60a64043536b88421bd4212536984f200c4247536780aa12bc0435365a3aa4d8e38091c8a6c3187c3c5876f0e7d4d7e0db81bb06e54d760e181c706e54d6e25c8686904f23bc4135357852a4d5a000c00d0002092c363824ea6b3061c116535780a608d413c5355820204247d1535380d211dc3f1888991da222238ec71d0b8d1e8e3c486cf0e9e1e8a9a8c4b9010d230e346879b113723c43f0886311aa0eac34a871e8d1b1a34348871f0756236447388668fbb226c34c87dd11854d3e37b85328aa323fc431454b8a9601fc2a8534d8a6e12fc278534b8e7a17429a4c48300654cbe30c874d0d8e4cba9a3c38908814d161a08372a687085417c82128c6f187431b5341902a237c3fe533f8abe4ca63c684cd0b9d36669948b051bf2177c2f485e51baa36646dd887b8f1a068499347df8fbe21ea99ec78d0aca4cee26985c8a6731e3499353378c3a11bc31f53358e961b2c1f18794a65b0eb4388932ca6672404432c8f510c94cc619c83aaa65f0924317532d875e1a443ca532b896a1a1a994c5ed1bf14c9e26993258aca17421cec8f5117d0e6e1ce808107354c8e3a186c90f294c862d98761263f1d1c1c9877aa63b1e140c783aea6370c543748401087e1ec498cc873262f23fc47e53158d960f843cc531382920dba988c7510f514c3e2e7873d07954c362e7856b0ada00ca249c45309251a0603d8081066519fe33f80850d01) (ReplayFast.packedGroup 6 0x20da416c8a710591f4647787d090ff23bc43f481f91de207a3e7c8ed0f9d20be476882e8e3f237438f47ed91b61c7a3f5c8d50e3d1a66462869880d31fb403447e58fd601a23f1c7e500d11f663f18068802b1f6400a47d58faa00523ebc7d700291f4e3e980148fa31f4400a53c18db2186c9e043ab8f0e0eaa1d6c78707590ec63c383b08f271e043c9479b8f021e6a3ccc7810f314c8e3c093228b8f1e142e3462d8c3218b2317c6190c5d522e02a948aa91b0154a465489809e5222a18c051286150060279400a7d31bd49f453c58f164f129d6c05327594e3614a938ca71f014c9c753a18f124e829e7c61d279d4e2602a9388a7571bdc9d5534b80a24d2a992c78d2649065e3c68196a70b1e3c9c2537f852a4dfa9bac0a726e95296153935a84eb014c13a427780a609da13cc05304f109f6029827c891f0154247448d80aa1232245c0550915124602a84908927015424947bd8f161ef23ddc78b0f751efe3c587be8f731e2c3dc47c18f161f0213dc05304f5097e021825e8b9b1e342e645cb8f1a172a1e6c78f079917263c685c88b9f1e342e7540f8f1a503a3d2c7890f490906311824088af188422b40e1809e038232fc61f0cbd056e028815a82bb01440ae416180a205820afc05102bd037602780dc81bf013c06f40bf807e02fa0acc05102b118e630e86388c7b187431e465d8c3e197232dc61f0cb5196630f865884bb010c12e426580860992130c04304c1098e021826288e3011423843c58f1e0f121e3c78f078d0f263c783c887971e3c1e553358f024cd231dc61d0c7518fe30e863e8f531e243d447a78f121e9a3d0c7890f4152063c09480a8eb010ca3a53ff8f1a4ffa9e6c0532799528e16582c71f1552862d987768f9f1f3c00a549f887a4752a4ec0dd0146029605286b6826701a409988070fc948c691887012455526e33383912559526693c92730eea4902596d499063a0c7c596549998620c545df5497891e188422a873ea92b1cfc097948ea9271abc15f82bd0e7e52462b385690065523e35786ad01564efaa2fd1a5250610f492551e983a6073404d80bea3af0e24a2f824923d219148eb548d8a36522e229848ca913029406f5487809e014c18554858d8e092416954838bda177c57c54818f0a1e0c6f3547f80aa169a6c3c5e90bca361aa17c02b09aa50baa3ec55d0b0551ee30392c8a8f3135406b80aaa8ef1324297547580de008c130513ba27643940f5900091fb186c372876b11f9218e206886291fb09a432448638dd21e0447e47e18fc2218aa39c7490d861e563c08794a8e3214c420c8d1108151be8fa90ab06a64a0aa36c81d032551ae1fe93d8a42309a49085393856a50223cbc7810f2d4cc615a933091fb1e549c988fc913b234444e546991f61f7c21f53d98f024f643ca545f8492517aa2cc24928b1519e19c8358a8cb0d2c39f5463a776515aa30c34107ca0dcaa2fc6c70c321d341ee8337071218b4a2ec359115f22bc4688852a8b70ac41e99408a8b31d3430c86c7062a0ab41ee862d05a620fe45688e7107d512e18a944aa8af0cdc1c4837ea8ab2124434484591fe2112a29c2491d5951461408ed4a89f0bcc17c83cca87301a4a1c80b6a89b1544439544b855a0baaa24c55f0b09511e46888ae9ddf3bbc75f82c91c551f9e46f87e700d1507e034941f049551163a486c30c320dc41b78243079e18b43ca9443915a239c47b544182fa021aa1fc2f504ed50f62ce8218902323b44085425830e509246bc8f511ae1c7a3f4c7e900d1201e4778806a8731fc43f24f0f9e1e50e4777543b9096229c4005439887a3a9aa1bc11102a136262ed85dd0bbe3622a1ad4331b66178c6c954338bca17a46be543182fe0562a17c48f0a6550b61c0942b9206216e473885aa8531d3446cc8e711b21c7a427c8f5109d1fe647687f88fe323bc3f85427831250960838086a84704240434d7f8be217d46bf542180d20934a0fc8270fc91fa63f48135118e202aa0ec047006e022c07280c5049e506e3fe882991be20a2a0cca371472021aa0bc0ff010d4c6698c843ea82b062c04353118f124c422c3c289049515fe2bf87270b0d50363c686f309a61f0439785c8a807042411680830aa54f463c586f527a14ff63c5876f0dda1eea9d3c76d27f94e763c6939c992f1e249ce48bd820e08b22fcc5f90366316a2fcd40d274e329c3678c971942500c34f869b0bf2198c64e88bd190617c4654876f0f7122f69d38ca719421b3c64b85f90cc6327433094030d3e1a7434d93c50ee632a432c84890bea31e22fcd3a7194e1b4c63584c116860ac43678c970c3232843c394030d721a8434f869b282a320c9e28ca90db61a6445e88ff11921c0c38285350a720c5c63c8bd30a5e17e406d8a98a82b4e9c65386d318d613045a182b10d9e325c30c8ca10f0e500c35c869f0d3617c465487b9282a1dbc4348c9d11a21b64460541596860ac43c394030d3e1a6c3df83ef18920cec1e983aaa823042c043486b90fa21aa9d3d3a716854eee42e88b791a222da9d3d41111fe23c41ed87870d724e9c9dd85d918d54e8e3c384092745504e37580c3062a0bb2a08c86305620f6c3c394030d3e1a6ca088ca90f7e0fbca095411a8220ac41ed88630f0e504e1d5833b189150462048c4891fb23f443187b18f061ec438b83aaa81f)) (q (ReplayFast.packedGroup 6 0x57b608b819502a2205441055eb8fe202c2af4c08d015e579e0ca881d0fdd579604c80f901bd1ec698b85510f61578e3c395e3118221a448287b0abc71c5438d9333a7664ccc1d555b989a6173a9a4d4912b7216940ab9348abc31d640a495df86de0dccaeec29f04bd576e19b838906b157660ef81672b8a045c3fe881502a14fc602293f0abaf31741e98b4496d70f741e88b6aabab026405f55d38846036c21255d18aca16a2ae7c8ad0ef157361f08b5eab971d648778582ab931fac47055c781d2039c8c355c58126031aae1c0f501d63fda83dc039007a00ec83d55c183060dcaadfc07d00f60e8aadec17d074156ee8c5926f0c2a49a2adcd4910b5156de0978032ab6b0ad417655b381060e82987c4a9261d56c64568902ab5f08c412555ad87c20f541ef8b32a5ab4b54953843124e554761e5951d078d56ae0bd815eab5303ec81655a7826e56964038812ab471bbc35b4ffb83d63feaad0c85106b5562e1fd958aab3f14dc6ae559da69643a2acdc2b92ad95666146938aab2f1d0c3cb55958fea202aac9c33907a20eb2ac8c07b0661563e15c83ccab1705343b6958aab1b1b243cc415b824a056aac5c3892b130cdc1c055879a3614dc68755858d560f32473c3d511cd560e3ac873eab031bbc3b984890cb155fe25d8688aafb09243a6862caaf70cdc46c557987b2236aabbc75f11b155d607680b6aae709241ac555f8d92557aab8c6c30d962eb2ab7c6f508361f02a8fc3e50682547caad556d87ca4e12ab5cc690a6e31daaadc3e52ab555a60a4937ca68f0f7c9a3556787221dea1dec3bd0e7d524ea4983caaa631ef43df87312a61559630f87730e7d544e3779512aabb1d2c365955caac71dac3b18df4aac31da43b18e00aabf1b2c5bc53bb8ed609a447e93bb06fd55761f1879aaab70d041e3531b8dd64c6aaacc7590292160aaabc2bf07915556330865aaaa71d2c3cb53a786764e9aaa8c7432959553e19d83acaa9b05fc0af554b853209eaa98c6ab07892aae55585e12a62338aaa4c07f08e1551e03f822caa8b1d640a48580aa870c5421f55418aba1692a9fc55d0b0154f60c383a0aa77118c2be553980f61552a9bc34106dd54d63b887c0aa6705ec0ac55318bce17ac66c933d199554be40387e2aa5b06ac994552b87a60ac41d755298dee1adaa93c8ad10cd54961dc8424aa4716140c484b30b7554861a0873eaa3f0f2ca8ec2b90851546e3c887ccaa330e4c1ad54dd828a5372a8bc6c30e921e4aa8ac2bf21dd544e2448528aa231334a07539da81e1a849ce550f8ede1bb43dc550d8d960f843ca550ba88e18aaa82c6590cba1a6c37893cf2a0a09d2a84c55f0af94ea69d48794aa0f08e412e5505846a18e2a81c44f0915531e2af94c7285e11bc25d85bb030a1612a80c5d90a6e4c029fdc14906864fec2c254ff8f2a53f6a0583aca9f7077c82454f9838a15faa7bc6ed0ede12b425d8658a9eb1bb43b7865f0cb253ce14d8688a9e315742be54efa39247042889004a9db0a6c13a54eb9102117aa74c45b10e201a2a73c7450c5553963bb94e391622382235c6d108d618daa70c2b9062152f636794bca9bf028406e54dd823a0562a6dc7db11c5536609294d782fa0562a6ac2a70d05534e3a286650ef153461538686a99f0f941e554cd861a0c3c15b8278a9970ae41e254c986720eb2a17c6d1285d531e2af846f0af953161f48420a987054ca60c8110fb152fe3aa8636a97b1d3c31b53d58da24f52a5dc0a101bd52e635087a0a96f13342e454b58d9e325aa59c4d3281d52c637a93c4a95f1bd43df54ad8bb252ae3648792a86f1b44a1b54a98da6325aa53c6f32789527636987a0a89f40140f08fe4a88b0a74132543f854a1a0aa1cc12502b150de3aa942f88de18daa12c5a70b4a15a40ac53a58d861e6a998c2a50d0d4cb637987b8a6370ab4460452b8d5214aa98ad22d0c8a4bc2987c44f091d23fe01b943891eb1e04a2248ef853e0e7a461c781118523b6027949c8d1f007ca17468d8d1e1a32473c781265923963c1931a91bf1e3c98748dd8f1e513a46dc78726612356024943691a3014ca1f48cf854650922c3c03b0b0d231e3c09314918b1b7c9d243b3880a0eca45cc10306650ebe3c383ae8c57186431546478c36191a128c03b04a1093601d824c849f00ec127424b8076092a22dc03d08b5117601e845c816700dc05940b5806e02d2057c037015d02c601b80b0816f00dc05b41538092054a0a8c04902a105560248154829f01240a74137807204da062c0470189032602380c8818f011c06340cd808e0332065c047019509b6025826c84df012c137426b809609aa09dc0390275117e01e845e84a700ec1294271809609c209cc039027104d601c813488f3013423c447b809a11ea23bc04d08ed11f6026847c8c93186c324483d91ea20f244ac8f5112922ae47a88aa8fd723fc3f548b191fe22c242bc8ff10ad1f5646387d49107231c4414835918e20d2415c8c710551fd646387f4911f231c45c47ff918e1ffa446c8c7111d1f4e46f87d29103237c440483391be20ca40ac8df1029202646f880890fb237c446485f90fa217a42ac87d10a9210e43e88429183234446048bb91a2233a456c8e711c921464738850910f239c456487190e2221a449c8711125229e45388ba9097229c4254837914e) (q (ReplayFast.packedGroup 6 0x499428b9022a62b36f429d926d25da145cb2c90409b7b151c0598dbd09ba14f498a96652b3a4724936860b25fa56442dd559dacc65672b32c07f010a0cc48c7926d0c1612dc93953159b7a14f42a380b32c4e59a404180850742057cb3284b7097212ac98a9657a4e65896305918ea62b1bd43df96272a1e595c17a93150c1640148ea919d21d21dd40fc858f15dd4c568e79309225a4bc411193152c4959968e482230c16599497e56699b7a14f426e854701665674b3191c90c0e4c02b31c10b0aa956768c7926d0c1615549398fc180f616ea6dec54701661e2c6de959d0446183430586072cc61bd43dc87bf0e5a59a47e085bb0d0249da7e0d27325fa040c1788fc0acd31bd43dc872d0f7e589ca87878b2cca49cc97e82f505e2586425c84ab159a599e98a9308accb589c041815f0dea12dc256926d25da44a4b2b85970a622b5ab31d6632cca01fc04284b7066249b2b32c5bb010201ec1989276acc70cac9395655820a154aaced18f020656748e48609239e59541989661810a596e04085baacab543c37a96272cae1efc80282f522f6596c04184bb095a057c8ea91c121d219140fc96258b2e2baaacec1031d4a543c3c59659200a0cac37a96270f7e0bd4178917b2c32155404184b9095612dc0af91d52382473c87486450b1a07e45754fc1ac3215526dec5470166543c7e080e3044e150c8c78f83239203948029657066258940428081054a0a5c15185210b7647548bd919d238236f48e74fc18a8e02ccb2a96591f823e0c802965d233a5674b30559181025642b30c08b018e1ff440a883306561a0416d86f52c4e057c3df90e905ea05a48bd828506f6597e0a7801104d559761518681074156760ea81f303f2567489e4fc1acb202cc111860d0c163f04af590412cba41127e0cfbd1f82597625b965b8d0216eab2cc32b2caf1bd417c87beacab151cb155649901e04d2af4c5dd2bd9300e15183308a8f151c60195e89b7b16343ba86451b79300e2a380b303124ca403f8085095a08b4b1383312c6a0c74b248c032ca7157c0d085caac931bccb248530aca31fcc05855e9abd2593e3048605260d59363799476ac971c843978580ac9308243df56278dea107c3df55e9a5fa180c980549ba606182498454998d361aa42834d81a4e6182493645478166543c0848d810de64cb43df87210e5e151c20f822d031206042c0522d83de30562df95e88a8f04242a3831d063e305491684b90d0e0204a4d522d821252642aa93290992526c040818702f609ec60892a7225a48b42f385db06f62f6c53e82030b9d526e11682032b72590aa4cc1090106021425584b7045a0e8497882071822165c8964c15964216cc5954c1197b23044a4d8c148a8f0424a4c85470aa952660418085097212ac25b83a104f60cc493c926524e6526490786450b1a36f22a3c54706564ca4b24480f90e2203a994c1890b754b560b895fc9b030424059854b2c7a154c04184b7096236043df86f52c4e0e84b1292d524aa492c2159240a5ab0c7418f8b2b164216cc96a4d818212154c25b84ab0972500cb1e854b0166543c20f82030412589413d8d81063a592c3dc872f2652300eb2685db0bc6300ab26cc0f0bba30026c0d27924ca49cc811920f0c8a163428b8d80ac9704242a996250d5212dc2e69643063e5926939860324ed591e35496458d361422b21cb210bb62c8ab13c6a90d36071c28440b38166589c18f831d278a1aa43b887bd2962529c58f85eb0bba297c5918203264958b62a8942190e61102059d627063e0c94191831d2962529ca8780b32c865914112962d05320a9c14f92310096183498191fd04622c9c01d86690cc65082b22c31f063a472429d8b1eac8702ccb13950f2c8647249b28609239e12ec34356438166589cb16860d0c164bf4b20c18b074158fe1d0962d887a302e30692a08167589c18f8325063a1dc4a5894a70a961374b1e962d1816154c07f8105200a3e0c04580b30fde1fe406285eb2bdd302e25c84ab096e47542d291cf0b4e1594ade919d0eea30742ee8c0aac7b021403e8552ac5b589c21e8223294e152c18f8325063a58b42a984ab096e169cade963b8c164a9ab16c1052c7a58ec045962cac7b03fc3039048ac77041426e80c50ff61fc405b962d8c0e3f12b13c7710f7a52c4a53963b0a96589426e962724e612dc2a980e3021203fc082918f20463e84111808b01621fbc3fc962d018958eea58832b2c6958e68e4860523a558de0929430ac6b49b4b19c60524ed58c6306926cac5f12743f3562d863a5894b139273096e154c084962ba31e58a63039276ac4f16c4305918f2806042410385530956169ab12c10b0aa602141985623a68e4e44b10c6bd0e960f7c3ca561f829a56ac896561d917621e2b0dc7530f51586627a84fd0d6d2186153957e872f08c402f8061106e2184416826f072e199412756178ade15d439f56158a420382b09c82f04d9584607c95d4ac1f04ac39f560d822204d2b05c59d0b75582631a86888fef01940318067049620b440687f72c0f04dc00580aeabff0194031800d002257fab02c59d02b9580e41687f6ac031fcc05755ff815e565409a55fd822604d2afdc8d52bf3204cafbc807026957d6416880cabd7022caf555f38fe21feaaf8c1372b4a0542af7c08b019157ae06395eb0ff5) (ReplayFast.packedGroup 6 0xa7c1304a3f82da0a1c98a4a2f8e9a189c1ac49ad9d263a341a98e509327047c04d93be931b187430f808311430204341488f8216154a32bc74f0f5116d60d481a5006516861f8945b289a110a1bac6db0eba4eca0ccc5e51a41016e024805b1fc9017634d86a30619016e7268e4f0096405402690390b42195c4c6966b00b62704822405b86ea18940cc804b202a584c8158e4d1c9e013481c85a10cae2634b3586532096190402e805b0eea19e444788a10b6a5c140ae43758332012c80a96132056013481c85a10ca6412c1ba900d135a41143ba8993145e09244ac49ed847a0d2a4d6c04b202a3934727804d2072168432b898d2cd627024c6c04d2072012c80a85a10ca6412c32b81991c9e393439487552c260dd4815900d13da4114b0b8579206e26347e945a18096405402690391c9e39344d68279005a08f451f85a126d2057251fc04d2072012c80a89ad04f200b44e0904526ae40340cc87552c2640ac4f6904b095e1a124f6c7552dfe1dd481b89930af60d4c7e949c182fe58124d6c04d2072021404089ad208a1674247802f02b926b60259015053240ac14d904b03321dd44c98389135906660259015009a40e40a58e4f1c9a1d64b7e859d0b42411419a823d0682066413c827d05360a64a58904b20561dd44d689c114b228fc3b48409070a50ac3b24199809a40e4b7e804b202a167482286530912543c8258199053240ac3ba89ed0bd229620ccc04d2072012c80a865320965bf4a8797031c9a393c3ac85a10b3a41140cc83a1200a40acb7d8775206a26b41fe8a58ae073934727804d20721d64b7e85a102f6066480256fdae0a5c0c3ac804b202a013481c8e4f1c9a5bf2b82c17b02fe401430590448b6b013481c805900ba16242ce85b520895c0e0a4804d207212b425480830eb2160cb80c55d0ac60572b7fc7750c4e28ba4c6c3530c4e2632b7ec15d005e59ac32b848eadf705ec103815f02b2049c2d045a389a614ba2d0c5a10b461cfa0ccc04b202a5bec11e81992b7a40aa0ccc43d0866408c0cc9034adf70a5c14c9023087a40aa9b4c08301024da2b7cc29904f15bde11a825cadeb0ba490356f3852e0a9432e43c5868e0af41e256f18cbe53b432c56ef8c7e0a8431b4bfb8a7a14ec5fd568b8e8a5a2ab76c1010a0d5bae07d94deadd30144027821aadcf06c42e881b1261a0f322e8c73d0ba15b963b493b2adc7187c3b99394ab071ffc41153958aba560a2e3d3950b8d5b863798410adbf54349dc93c2adbb1e4ca6d8776adb7191c3bb84730b621692b6cc4892b025b2c2d7865f28620a6c0168274adaf461cb6ad1a708624652248c4ab09215b4e23985350a515b460be815ead9f536c3bd48b1916223c2b66c8f911761c0a2e8c5cf09b21742b65c4890ee61692b64c7db0f295b1e2d681b10d6a0f32b62c66d0eed4dc630f9370ad8721ac48393b2a66f1d5499b56918d8e0e4c1249690ad830ff49d956bf8cc61b649e156bdad121ddab5dc77729c6191ab5cd3b30d260eaab5bc7792d6b22b446642d3863e0b4aa33c39328cd5ace3b98658a7871b049e156b189c60b52ad8d5b127655abe1c9833911ae238c3bc56ad85420992b55c3370fd55aa61c883f128b65a9ea26843ead4b0c7c21f56a385620eaab50c23504e95a7e15383a0aa2b1cf4b2c951507955a7626684d708e159feb3f8904ad3711bc368863f06d21612b4cc3690afd5a5e45588caad2b573c48156938cda5a46316968fad121de2a17c46f285e15fc2c284bb2d1b15742dd568b8cda18aab44c8ab11c5542ea8588e8ad0f0624b42c10904595a0e1a2813f06dd5a062af9544acff22ec382567d8e960f643ca567b83564cfab3cc645261559de2378584aceb081ca1856738a96155407f8532ace307acaf5566f86a6092aad1c48f09164decad1566d82ba59ae09481270e7d59a623b88039126200ab32c2b704e6596e3788308ab2356443ec450b822204da281c50b0d42140ab2cc347057a0f2a407c497089604d4407845aac7f1914136563b81da00dc0b6813b10161fd49c580030161584e0be959d85320e7a41cc64504da11f44498838ab232044417814f04d6075416d80dca62b03b401b804902221fa2608c6a30d6a141a40dc7570c7d14c6449881a8a5714ac2984bdf8dda1f02575c7e51097212c193482588020fcc1fc8cbc8a8f584c41240b38a8e02cca878aeb18224c545ef91c926ca18248e79353acb61a1a5efc0b315d6151c98a8c112a1e1e2c5ef86f527d21ee439087310e5e4d4c75285bb010201ec0c581850d0e154c2aa919d285e1324a4e8437234a0fb41b8858504be13e411b86b697bf02cc575831d262a30442a3950f26a616ec040818b02fe09ec343919d21d245ec8ea837b17c6199c5ef5353a39e180c8e9531581662bac608860b0c0e10f498385bb03164aaa608caeb0a8e020c0428c112c7e47249b286090976473a608c495010a020c57583250646151c25b84ab096230441d09591087a473c8e091b7262a05dc026844b007a4d4aac8d63b23394c568e7858d238136f604295b2982312e4042808315d60c7c18e80b32a1e178c2f58dbd074230426ded62714d52bae2a380b32a1e36f42f1853b0bd64c5404180852cca589c5518aef07422bac1c88667254212e495653159b7a1434059950f09224c542a9810b01fe)))) (q (q (ReplayFast.packedGroup 6 0x662b38c0e52ce14c560b393148eaf1d5cb4d535389764d4aa63c755298d5b9636d96e4afdf05fcbf757d982de5f62a11c05128450b660b782d8ae9f03acba74479894211e2328c29b0ca15d5e2549756ae6b05acb9a571985025c62c07c16d026957ae07295eaac7f0a1cb1f566f851659baa69c75f29a55fc60bf97f0ac370facb0d55d581f25752ae5c1432b9558261509608af1f0a6cbc7580d8ee255baad7c2812b5d5a2e35d968aaceb049cb3a55ef81ca57bac05c29d04bd571e07595c6ab8703dcae1555f8d7a557aab8c6bd2ae123560b288d491a30a5c46843b38f0e0ecac04c2a311715a8614a96a080b7011c02d4bdf8ede2f7ac03c6d32621540e2549502a91b12aca46538d846a4e329c4c4a927114dfe021937ead871bdc06d8310a7471024b6193a2815304b405481b4b00b0f4418e97fcb0070f7c18e94692c415f261a297c8b0034ea4b7257ff87221de2a33c74728cd5ff61f996a72e715fee1158229010d5fe63458691266550561519414afef11c401580beafeb0a7419957f3854a1a22bf8c59f02b95fbe2cc815cafdb128c07b87d8af8b1d5431e457b87a25f122b9c5730af61cfabf5c7730cb95fa6024816b0fcd5f9e143862704620932bf2c51101d61fcc3f7887d0ff211dc00780c8afc7144c0fc80caafc31a8429757df8dee14b2beec2932fb705dc3f34881807a22043f3800908b557fe35586b50a651fdeaff87f6afb30d4c09d57d789d657aabeac2e32e515f4ea7a867e80cf0764b94406580ca018c03357d1831204249f857cf901257f2afbc1052bed4d461529350af9b02a405386b6af9704242aa57c9868600cabe3c51303ce57aabe2c3392e725c0c1ad44ed8d9213042eb84eca84705eca1155218f1e5482be1c6f5083e1eeabe0c3df072651cca6d94d2ad530f4cb5457bf86860d149ee41a7834e068c9df57bd85fa03f447657bb897e13b2bdcc31f2a1a5ede9dc8706af6b0c7438257938c42187c39c872d0b4a3f06255848c8e275d2c08b9792861f01fc7e04307861e1aac18342ed8dbe0bb234cc7150e261a6232bc6cf0cad5ece48088652a9d52ee07d94baaf6315942e457af8d361f02bd6c195103a2012afcc1112bf158360b2960caf571fc4bc157a98e42160abd3c0812f4b01f4116488b911611daafbc4fb017d222eafb888aaf47037c06e850d05b620e2b07c48b2eaa123a096c12d2c1d5e86274979f81165e7a99bc6d1266d5e7e07280b0abd308c413555d98126039c0b381d72bd25762bcec0210032061425b8086af3712b4043574f81265d3abccc4e92ce15e5e290848aac1705fcb0555cb804e008400c802d2b955e56298847aaf274d040a7574383125d0a328c6510d0d5e461a6839aaf1f194c13c576983165da2bc6c18b2f1712ec2dd5789869a04dabc3c11102ca1624afd578583fe0562bc1c08d01615e063b8973aaeff0a9c043577d831203ec116570f831208b2afcc1652bf25c3abbdc6a10a65056e0ff815aaef30624bb3577781160394063577583120424bb9c1d504595dc60bf815caedf139422d574784165d1abb2c44b0b2e11da9b3c2a126cd21fe3f8887f2ec924d62af85ca926724d44998086aedb1bcc3df576b8b2e5caabb4c2a707455d9e25b85baaecb13ac22d800f016158be026962eaec708e41a55761802e007c043575f89d602c2baec07b00fe5a32badc45108e15d66026844b29d1019e03382c92bfe0934414882b0fe6202c057800b02695d5e227930f09165d56377865aaea705b4afe409f813a027c35b5751852a5bdaba7c511018d5d360f582e301895d2e0f595c48fd300e43f45749807205c425187e888f3112c3228478a9bf083ca6f574782fe056aba2c55d0b5d5d0e01f8101010d575627e95d4ae83147429186b6ae7f12dc2aa573d892e112c23b845b10fe222ab9dc6f30f815c5629584c90a52526437b9714ae730f441f988daae6f1d0c3ca47b187ee0ac43d845278ed20ff41c493192765149629285270d6d0bf617982fd0d6d203e089880eae6b16440a85603816a580cad742d982260d4c09b42d185a21a4416c5609896a5822b99c231106e20b4125831504d55cc601d816b0092129cacc572f8312551eaa39328ae5b0a04118824eae57059408881ef2bf54d460859350ae53024c0624eddae523b7421e8ef0ae5310e421d8edaae4f182c7a2572581424efab91c0e72bb1395e0288125277e06740ac4e539ca63aac77883551cad5c860738e44ae3f1c0474e571d86a205bc09b571b82ca5c3e088814e9ae7198c6b95451ae1e514475d40118022092ab8cc3552b5d5c5e07c971581320372b89c0ed2e2302340574e5981ee03a47224e53ae2239641a78e52ae230d441a98eacab830e6cae083a0ae1f0a341438ea8a83f08c4a0f570bae161f8ab86c0ed01ea388ab03c7e70fc61fcc4039606ae17201c09d436786ce2962b84c81702a15c1e041808507455c162df8e7694b318743118a58ae07154442656ff82ce0542b7ec04d009239c2b7dc72d0e7216a2a31c0d10a5d3d0ea3186150c263d0aa31cf3b0c223ce2130c61d0c460a8413048fd8ed60fe447e826928c5264e0208992ac273aec73183531e0921c6034887108bd5816258810509f61552a15c86507594da630e861f00e201bc34150379e0a10f47754e4f9d423c0421e8ee894b3) (ReplayFast.packedGroup 6 0x1f2c3d2595783760862c0bd7f9302d4ec636093b0a7671ba49d959558db61af49d459538f961e9a472c3dd11c9654639483350f520f3c1d5594f90ce240cb5c594d81aa02aaca5c6cb07c24ea2ca4d1d3255610f493b59478ee21ef2ca2c5c90e5e1f023d3c6d307d21e9aca1c1ab261961c620e81b130e165061fa83aab27f1dc4208593d83424cfac9dc34107ca532ac9cc3e12a8564dea6d9566b26b184c933593387220fc4ab3993191d61f7c22058d182220594c685921b2422d3ac97c41f2e7564aec95954eb25b618cb78592baa4e559ac33d867088d64a65d686651769649e18a97dcb24b0fc4a335923887e231443c592194c6645458c591db23a559ac84c3933211647e2448532b23b5aac47054cb8836532ab55c7632d55646e3c3833b0ec65724ab359198dda1962c32c31d30c91f763ee97bab22f0fcc1e883932c5a5ce2c8ac771320560f636c86670ebe60f2c89c6cf0c7d643e18e990eb22322b4ab3580587266012c87c6df0e0d643602280430c7d642e11183fb088964261ee98b4b1f71074c7d59078ee21692c82c22307f61102c81c6f5083e1f02ab3c7632acd64062668506b1ff06ac15c94ceaaef186cabb58fd8faa202aaa1c3f92a8563ee0cf955a8edb0f543c083f106761db4346889b0f2963e62a88694a7934f24c7bc6ad0e7d4f261a193c8b1eb5f2439f46958d2a1c6c1d558f389a61732c78c7cf0fdd63bec63923cb1db1b4428258eb807e01040e54c2199ce0fe461054cf8682533ac74c4a50fcd639e33084590c6d639620c83c8b1c7502ca8658e1897e2302c6fc6eb118163761c4835ab1b7014c02a865e906b09ac41a8816b0fb1b64c3e58d994e60c545434bd197a20c545a058d797460c5460d58c7b18e4942c6ac6d90cce1d7c32456a5aa1a4e44b5258d3886210f48d558d1ab4e053ac67c113026d6336333875f0ef118ee368863ab1970fbcbc056a587c25a925bbcb6f16e256045bb58c9831a08740e65465805e00c4a3258c78866462ac62c3f3056a0ebac61d45b2a4e5ffaaa7c3f12a9d630630d86e3118162fe2b2873e88cb00c42329834b07b60f49e158bd8dba62aac5dc6f709a61adac5cc6d32c35468e21b843d234562de04180810d1162d636082490cda5a4c316871728b962ce35d866d0e0562ae29c8702ad2f5a2cb4b8702ad4f0f4cb5396a2918b1b7c42488bb118a62ac9e158b18db2199cc2158af829616bac56c84911760bac38298ab84ce5552c54c2b5063a5a9c1d558a78dda1dbc32d58a5ad4e5022c51c31f2d51628618f8442b13f58b4aa7589d856e09cc120589b84ce196a26fc4df0e0d626601781b4b12f04b40da589595820f4c53b5893915a1dfaacdc4192b3555ee3b1957ab123040c05f588fa26a07bc86c588d8d9a2302c45d0e303f23ffac44c45109b53f767ee90db03f23fe27eec1e303ce3f72c43c66711f94f9e36e93e6b10b079c7ed5883919613141ce58818722538e13494e2b0e761cc8be587f80fa01ec1d0587d8cce1c12c20d841194e0e24680584187226102c3dd1450b7e48f2c3cc1e321ed61de20d82b9079161d62e585cd0e7a1ad41e5587383ba45126fdc66d1bf561c61e686ab0d6a1f04c37c72f0b9d13fe27b84ff0d6d563e20d958ead271aecb49586da4f648d421d9192b0d71a6c3548500b0d30a8c1d058678fbe23aac32c6df0e09615633082430c7130ce61998551781616ec2d8ca90712340ac31c055090e00cac2ec6a90b9d5afe35d86632d7e5a5cabe5297854a0cca619c31f062a30ca781d85d086210cc8c44eff9e063bfc3f55109a212165c94b58618cce37b2c2fc07f2809617691d8435232d616e1c9839118996166257984cb0af042c19948f391e61ad42e65855863a2cbac29c30928020c42c28d3cf04f1613e9c194310b5d6136b7786870c6d612e0cf83c8b093067c1e354e38ebe1b64333864929c61de2c23c6c105a961162818507008a132ac21d3c32d6a5ffac20c393189560fe9e78639265618fac1ed6b50eed60ee1d08370b07303f41995837a61a17441e658358c7e5bbc12e53db8dee4f6ac19c3fd2dc960c615c8419079960be3a298232a4e553ac16d3cb119160ae15a833b04d221761bf82eb10922172c14c6610e0959fe18e967e81a3034429558278ed24c5c2a893b30d265022c12c6c30e9218b2c11c66d2ffd4f2639e83452792173abccc6df2f3115b62b585b50b9617342b684d9006515ae2b584d70b915ffe3b197feab8357041b65695ad2a0dd2c10c2a70d1159fe36d86bb06ea19b4b3f546787a20924b51970328cd60661e886bb30321f84b51581f8db60f7418f8526b03b0f7418a82ad2909606e1ea82b528e6502ca04581984920ac4169581787aa1e54478855107ee1da4a04869327516056257848aa7f30c749fc58138e9a19b4c0056b7ad6e1c12c08c3e3055a0c5c99a8843a90a210c47d53a9a7524ecaabcd67d281655e2b51c33907ae5a8ac00c38b0ec61de2b0fc1d52c3d524e3c7949281531ac405457fd8d7a6002b99c28b2e655d6624b9758ac070a04b014839893a20e2b48c74d2d2150be3aa942ea92f0154a4b53a38ed24e8abeec3d12ff95f5e25397dcaf8f0394beb57b981da5f1abdac6bd2f715e6635e97b48e2707ac38947b187a61ec2ba6c0eb2f3121fe076887ead37024cba641998bbe)) (q (ReplayFast.packedGroup 6 0x2144cb5424587220cec3c387630c321d14c92968b0cda00f43bc88e311ae113419d8a770e8a1d8c336877911c2215ccf387870c32238c46b862507e2628c6dc8b470ab6604c470885711c6213c43287630e8a5a4c122833b07e20f44c1783ab06b60e0404a98fc8e3f1c7cd0783eb319329dcc6498a31bde195c70158c9978e195c5d9471f8e3e155c3a2875914ee1d8ccd398c907d6380a38fc7450c3229dc19d87870ec6235c38f88e310d6608ca2d8bc0b1931d143ac8a770ec6669cc6483d3178131be1d28c6f0f221f14c95839b07220f541f69282b25731bc3ac814932560f3c2ae85810b62684e3a1956711c664ce43287db28121a443ca592b8aba1d0c1ea98c982921d642c085b132566324c995a0da9b651ca637ca7718de1f2cd0687450e8e29dccfa94b5193567d61f593a0b30f628c5a345478502151acbcc61d330d62ee39d9978adcf1074b7344658da21192bf7c78d317559fe200967eafcb1264bf257e381d65f8ab4dc0e92d3555f6363957c825304a4bf748df87d206ac1e5872933ea237aac8c04b2b214fee39493faaf470a1cbd15a1180fa1552637ca7718de683453b87cb0ea215749d094b507d60e441cd9a112d1637bcc518bb2b4234aac22c84eb0b0a07247d4568b87221d8cc92866d2d1e5a2ac92ca77194a64945e0545d80fa1a22278c4c10ba613c2316c6650c5a534a6bdc6c72afa0924a2e4c6f8f9629dcd088d7b274252d41f58c6eb42352a4d07ca77341b2f1cc518e02b41705041a559a7829255142c285b1334d68263088440b40f1b1c332957d2d12534ad02c6651bdd680e1e79806b32f0cecccb9392b3871a6c9e24db994ee36e45ce99c3190d35be25b854c98df29dc6378d6f324a2dfac8cc76f3231680633099ecb3ff1ee49b587bcb3fb0adc2104c958cce199464a59fbaf624cf4a4559f98d9e6432cb1c0770086010403a83a106d51d4e3a983eb32c51f863f083aab3ef036c9a747dd8d9a12fc3ee57bb8a6e5eeacfac6a10f5167ce35d99f18cda5b14b5a99ecb3df502c9c959ed8dba14ec38159eb8db21c0a9c1c78b0ee21cfc2d7938302fe67a6b358158b3cf1d8c025804913360e2c1c159e58f9652d2af8c1112be1678e43299e1856a0eaa9f3c6bf27cd62ce36e853b316553f61ea94fd0f2d66c66ae98b9190166ae3b999aa94ef66c453b87ab33bf1d44cac59dda81e674e3509310b36329dc3d587c733a60e44cd884090bbe2e9ca2d83d30aa251eca1059d3b362674acedc5df1bbd676642d994e8c5b5a2431659d3a96624d40d099d2b3af0f441ac59b187aa66c2ceac44f08e1674e2f485ed15c56746c3f9358b39f14ec38359cd8a7a1afc38359cb8baa17645b958e7809601241c244ef8e06639c2774db18eb215f42c084691b61638636498e0b39304b41a559c788e21612ce2c7870dd20ad446059c38e8a0cec1c582492d460f5ccd18866b0031d1cc0059c18f0e0ac436088c0b37f5a2cb6284590b6215f2b62c7452d8966f6456994e9aa714ec29e8d52b37714f463059b989661612cd7d611312213542974db1828e021a6c3c4590b0918b63a286c50c5929de6c38a770bbe66e2605c6f7335d29de6c383cf3362302c20483a507da157c0a487592d020e44c13858510e664142208a77043a0684cb981cb0b9e0c3c9c34d87879e102419d8763329e216ccd88c0b05624e8c37086e70bca177c6c394b31b6237642ae83910ee61224c578380b35b08c4cd64d878bbe17b46c88d8732e62b8acdcc3cf3362302c5d359b787220e02cdac5a90ee64e22c7ed8fd2c1966ce35a830ab3631d8c3a1981698170fac3d587cb079e102419d8763329e216c1d2839b29520e44c13837f251e21cc1338423087e11041898c0b0dee574c18586a3192d302e2a58c0a8a8f08c42a3824eb35f036c18559ad906e20b413694d3049966ae24485aea973172c2e687272971605e19d8409302d66a63b986f10cb505e60bc815cb34f1164b5e558987165622cd2c4d30b915ace37896b2b0df134cc37932cad2f19b4b4b57fd8db65ff2c4dc6ed0ede626acd1c85106b10f261e486ab327d667e34d999eb3431af43c9599fa93214242588552b33b120c22b55a1ab4223daccdc4cd330a1c9c2e4599985624e8accbc26910ce216c1bf599585360c1a067c07d019e5332cc9c17d02b95b2e0d096cab3230ad4cbf56bd8cda5af4b45598f87d25472c25c3e9309566363c382b1311b12fcc4656cb8ee61224b6596370b5d662e0d09324ad8f06c42e896c6b313199c32342cf858a0b3c46059878c3e19fc7a7483f907e5212cc2c6d30f514cce20686e9056a4ccacc1c0db0dee4f6c35a830c915315444545981aa6a1aa4bd8597f8dd612fc9e558df898a637ab5cd3170aa25ae2cbec1a909b2173a431c3db05621b2c431597b899a5ec2cbcc7250c3a4dfc1b657d581d25f52cbbc2390e7d65ce0d08196b2df65bc9e281a132e565d6bd886a9278965ce3549324b2e31dc439f596fb28e4dac9e2596d8f6220eacb5c24306b165a6373994a91cb0e4c3ae88e4b2cf3c0c94458eb845a63aacb2c8650d2a0e72a8ec1ab30e916b60d58341299e547435a85aca7934f2499259638f521a84bd8596187265a9acafc6f52a6965769c89938b2b71544b5156f189121dcc37796f0a76710049d948bf8c361b9413488beb2b3) (q (ReplayFast.packedGroup 6 0x2c2a177c6f50b42377417795351b82179c0d08b0a85df16846ee8cfb05de1f3420f8b0b177a4c341c48ca10bce1d4c6e042efa8962c2c1778c2f0dea4f142f38dc085df512c58582b5081661bc4348849080e4f14a53950f0dae36846fa80c305de09a467d4407b0de219c42d88691092512c585840b056a3704203932d1b42504c5de44078ede33ec6fa8269080d61be67d944b161616846ee83b3031a61bc2f58da0a897589ca878cfb185e37d4a25945b1779512e20282690dca21a4424944a8b4316842ef8e00aa87174c92345a1b49e17742f085db1b422c2c6e086f3322a64fc67d8c2f1a922ef4195945b062a0f4c2a885a110e6181caa1838919420fac9235a4f8bbe17742ed8e011b4268746e05a4d844668c2d25c6f30f9a1efad1fc6e5347d4e9e2eb94aa8bfb36842fe8b0a880f101c9d35a498de614caa25d44b1779653e428994eb32f12ac24758f58eb21e3435684d931e963de3c698f70b9d4f263ac878d0aca1dc49e458f98ed6665ac57c61f0ee6122437799ab0e7e197cb3589ec9187135406b85328e3702ec28447198f0e1e5447c88f131f262ba38ac7190e1e1c5438d88c2b48f5ce4b459864b48b187c30e8684adcb1024b725a438d7a1e52229c65f0cb6114cc0a5a418d9e1f32d1fc405272609a4a2a82eab47b0a8412f5a3b868e0af41e65a3987126312d1bc6a3262168d63ac837306de0a7ca9e53d1a7a20caad19c4670b0968c61fd9346b0070fe4c015a2fac825512d16c09b006562fe3c698beb4571d64021804106e1518e2a49462b453067ca67583b8eb201dc021804100ea60eab6ed37f0cbe5b7432d561d863e297a3e9d61d0885016640487d300b204dad13c5db0bc6331a6c8c5db0bc63642d12c7cd2a1d68661c89a18b44740ac88781df2339686635d866d343168861118aa2a83f012ca0f585db0ba1f02d09c3d534254e469c89904b43f4ee4cf65a1d8f9a529ad0dc1d7088162ae30c9991119262aad0cc31d0dbe5ada986c3d328b65134c8243c387864c32a50c761294162ae36e98aab3231e1ccc85a17846e0b02b6dc75f2db5685692f862723c552ee10094bab41f536cb9b539fa73e4f6acf3ccc714ee3452ce9c3d507ee4ea2b5dc6652d7566fe36d875d11f223dc47888bb115a4c5c382877908620dd2cb4c3fd32d162ae33698aaa8db22eca3659a799fa29dc6a559a387226312cc5c2ad0739661e189830cb2d706ac2e758af856a637aad3c07f010608b2325c11102ca569a1c2c64b070a11ccc574b078cc62c1acaec53b321d625ec4b87c0b02f1da4c0b58c5b2ba5432c4bc1a130b9502e1ea98c528165cdab6ec4af05421a22b6cc3d50f2d5b0637796d8a8db10dc3824df1a8da2012697c75f0d7a199cb6e48b18d7a63544588792882b105465c4d1991f222ecbcc4abb8cce198c6f844f1ad8234bc2788abb312e134c2f58d18b12f5b04a078d2eafdf24d4a0781bf33a55dfe3a886d3300e16140e48508ad8313c42f08abaacbf5f34c4b55b9820e0ccaa8bd5952c1935163aa98549a4b12e4bbf4bf187261d1c3bc44f19a8a34645f884f10bb63492a3bc5b3263d351e18f93e69a8b13c42f18d249a87157c6864d418e5e34360d095b889e313c46a38d0d0bea65cc6974d398baa545a686cd191a1a134c69784f132d534362788d47281e597a65ac23f0695315e15b97ee97e352cc6974b658312021c25684b70a5522ae3b496c089e313c43b8973b1a321f0435485dd331634ba278d91517e2661c1f78cb509e2083c4558d0d1a820c746a08d4307de02cc3db87cd18ae34e438386c116c934e629a853b28ee346262bc39111a61f7c62b48ab97e2350418e86bf1156351429e87071a86233446987630722221c45687df087e0f3c2ae87510cae66fc69c48ab9a861d0c1c896a516c913c6c8a8d4107de02cc2788d0d0f9a35045f8831d196a350c455839110ea315ed01843e91570e443b186d3115615743a89807079e10fc43b88ad337e34e43ab985518ad13c66a0991517e20c7465a83ef330e1afc29e87071196234c44a87df032e350429e86bf1a5e13c40568d430722111421f821d079e073acc3cd410db61b7c6a3991517e165ae2ef8d46acbf177c697541f8502507a419c8151066597aca6c08b0189650e2598045009e03f4a0a550ba9a61994a8558558e8e214445695db30aa6002c99c435251d04ce0b88113026564ae15c994cb24b067cc185911b286237ac7ec7d51046064ac72c2b9033e6392c71c75906e55576aae83e30492668c47b574981e25d22c64c3e52a6f05243ac9536aa530ae4a9458c3b04a510ca8b5699a66e11bcb4c569384120c2ab45c8bb10d153fe2bf856108e136e608887e898df1984c004a0b87aa64ca42bd8e328b51c7e26088c0870316ccc88424598de091438f8791074a1f1453b839107aa0e6c784874306761e1c3b183f134264a3c21281d510ae1af43ca94ff11ee23ec42d88ad11b21f7ccf383812ffe046c220843f0b1605ac33a86772dfe0c9450594c090af29dc2d98dc48e3f09143a18c6f14ee0fc41c883d5342616c4b4088572d4a2e7438f8ba890af37146f0871f8ab21db22add3af2ea2196a122c71f14ee09143a3998719490916637871f048a683cc6483cf14ee0e442ad98a333ca2eca2adca77067637bc5e08ca53186516c3308867275e) (ReplayFast.packedGroup 6 0xc4c30f862305b609f41b2861d1d860e241f483e5168e327c64d8cab055a1b941759a63108d069e30f862305b609f41b281a71d863b1c21483b904063b1421c8e8e834f0b6c30f897f04d229140d34e9785b60d9430f8ec112fe09a45229a2934d610a474b8edf2dd60b8c71f5a298c3e09a416d83650d5e1cec1e6842934e23b6c1c49a29193d69c630f8269062a2eea760c61f0c460b6c13e8ec10c3e188c16d827d06ca3b0c1c88315178939be737837b1d896816c4b8eeab05713c41348bf88d0b1dac372840530550d96342836501060214d32839886cb0e6c1b286850c3a1884c5c8470b0c3618479856f9adf23a6a342c6851bf31f1c7a78dfd0c3a187c1779a051bf13d1624e849b1e8969be07782c911fd618679e86451d9d5be674786451d45556630f86232df13cae79586271d6525fe4d98a4704d225fa1b2c365053e296439c96412ab10d961b29860b4db0a8cc2b43658d3a1f2498887390e4a16141b2839a9e5f3d3c79786271d796186342861d1e9e3cbc75e862730c237bad35c1ad035e4efad2ec6af0e7669741e558719bde61c46525a498d5e1cecd2455b384124d62544cbe507f62a229dec6af0e76188c310897d17ca25fc1f88bf9277a0f32342c61f054e1874ad98684915355f445496a2b4d312ecd33579b854e5e6ad33c2a53489699639d861d0c460facaf05a638fb651cad30c61d0c3e0a9cd304e1b9c363c4c2738f16b4c312d43425a5f9c223a441648e8cb4bb257c4ae81a6b41f683c3bc57c18ebe5f02d2dc2972799696639d872507da07141b85a579dd23ae41648e26b4ab13ec2385a538e721c942c25a518c3e18842ce848e9d933aa43138ec8b49f1b242ec8798a8d351a4a395a49834e0f2ad1cc1c3036e523a38dc6ad0d3a1c6a2dac6230c4216d26cfc6d90dba367acdfc69d0e4a071c3d459a5840e08b2ccec29b2799662e39687390e761ccc392820704065252c1bc61d0c3e01fcc1b596b8db25b7a6fec61f1bf916d62da93fea06f40dc75158f3837e05040e4948e9bfb618433686631bf9618630e861f30c237ca776c7011dd93b7676e8e951d2610dc74858978c3a188cc05571f9d465c7c748587184922f023f0c2b1067210f421987e1290961be19c874d05620924a42947106b1617675c86271e59613e39c8725301f12cc2c057258016603aa72c1252e4919263af87450cca53943244e979de63b7c21e8e96b06f01f434157e1896e154abcdc4b934892c263338b08a82f12dca0b55cfab9e23dabbdd1731f060b248c756cd8d965cdab65d1d30c1a4c02a67d4cf24ed558e93691fd05923ef2a67d2d9086a474aa36c31d24ed512e34d97e0a827184497e53e3862a0c7c4ba53db8aba4c9a3cdd5a10f354d9e1ea8798a64b1b243a186672d9a52aa94cc69b2ef54896820851725d934be3a18d2ea2771dc42b28cfa9fdf134cd244fed8de613242994f8f844644ea700c06d00e216ea6fac6ed0ede636a6eec4ad096e14a26e0d3db332e67da1bac7430d7a1b6c3ae8dc106ea10ac21696b686eb37043a186bd0db61d741ba969528da24126e0c6bd0e8666fcb9b47d3863a1f4cc874da18d96662a6bac04326cd352625689c10b3a00bc2454b0b9fde4e247f644939f1e3e8c14c8274878717942ef8dac870b1da41fe945683630f0c1c281b109262c2a67dc05100aa16ba617c9e913ce00ca249cc2f092617a49f18ade985f17b42494b0b870a0f0c0d884930bca17b457645d18e62613a249cb0f0bce37142f593e31b4906c61e181b112690f0e1c28d4d0bca17b42f48d27157a21ec68d4385870a0f0c20e84931a36178ccb98d268927350c1e1c3c3157a179c2f58d27267a346a1e1d4b3070a2c2c24985eb125624a458683c311bd124e1c28b0b1556106c617892b12522a1c0d585d1092635242b293c931ee2a5c3a08389318a29ca249c41b150e2aac39787710f6a1dbc2e78aed160a0bbc249826908ea0e44912954b253130be1c285eb16172aac20d8c0913d2279c1e181ab331e533c6d18c7717121d2cd1c4385961630bc67d81ab070933ee67d8d498bd6178c5764cfb99f62b7c2f38d8299f75cec269872f32d530be5858abd185e179c6934c2f96162af4bc085eb1a352c2e2af989714961dc469385e3281a346a525c1b130e21cc439e985c949313a42fec5132bd516860b595ec88170154bcd43b38992118ccce42ef88160bbc6a485a11bba0ecc5248b0b083a38042f485e50bf929261d985a11bba179c2f585fd9b824ce46d0440b85de35242d08ddd14962924203c1ab306d0ece1778d490b4237740d88b0b0bce17ac6e0933d1b410bbe1778e01076617b458543b387661684cb98ddc87670bbc70085e51b810bbe177818d0b4224d46ee4385a64a1aa4a9a42ef880e16846ee81a105de370420585fc85df0bbc617840b1b421bac20385a11bba1dc467d833b080a0ecc4348867116e216c1c28bdf03420e942104ca1841a58da1c2c5a11bba15946fa956304d20e125dec5652d95102e2d08ddd334a16842af8ddc880f16846ee840731e63682203c40b0b42377428684070a95102e2d08ddd149629245de840b1b42178c6e093c9194233ec1cd8389229d2ef62d08ddd0816368429b8d75080f13345de42ef85de102c2038da0977b16842e68ddc88171684c798ddc880f178c2f58dc1322a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c1718ee3054a1ab434e850702020ca2a1fc49b2fb52636084898d045911f630e861f0c423a74258931308e2384426e80370116039405895eb0fe61fbc0ea87f901920b6c23e999d1d1e0b8ca1f8e9088fb202443e80471d461274adb8e9f0aee3944b068e6908fa3a4c0b782930fcd11f6aac8ea3093a11ccb7c847d0b125b42adbc49d008e1ce439285b12fae160474983671d1a0a34bf494dd1cd1521ea43952f8c0a3a82a43c6051bfe1ab423986a5018214d429694872799514613c9450a9bf03049e654878d5e1cec30e86230e4a06e4cdf81c703860f2c78c8e612bbe187431182631d72514e1aa8c4f18f60f6c59b543b851a1fa2a19c7390c3a1884392980f08e14f36356861d0d3a1884283847100e2613c214c14108514ef6361874927b14ee67a78eed1e814c4e30e86210962695294bcf350b2e39da81bc40d027d3cb609f872d0e72187c9c485af1b1250ca794cf290b1a163c7384f299e66165c73a415b82f6056a78ec051024a3b6a789c7390e4a1602788c5130a2e3cc2785d5f3015d3bc62569a509d63672c5be4e99942617545214e81810a16ea4b2c37d12c9396e0c297669c3f04749df4dff9e5a37fc72d869d0e4a387c77887a89c3f1ab434e8f110a12387c7968f0b1d0216fc39c85c91bfe396c30e86230292098c75886071d32071478982cd33962e9a778c1c51de13c467968dff1cb6070c7784f0b9bfe396c79681b71de3181c74c411f809e047a775c61f0c42665a76fc7f12e213b6e3118621007e68b2760c29705ee4f3275ec08d01de02ba755c08b015d38e617c94de9bff04c4d2949c78226271a6fed63f0c8a004c23d4df9840a08b26f6c04b050e1f8a681c6230c3a5772614c00d015d2f960bd99a49777187430f867e936706dc08e89b2965f0be41954a898d5a1a742809610938f05b409b49b380a2523a4bfc19d277d23d63a6874b1761209607380f31c7110a60209a3886cb0104c7941a78cca198c177413f977610a40d383f9027e069c1f793bd151104fe0d383ef0d4a1abc30f813f26ae2092184c7052772690a09fc3650e761c941b89a2b0852069c1f786a50d5e0c240298bd5061a047c1e6813e86130d9439d872506e268ac21481a707de1a9435783090622013c08f88dd027f04fc9df80d5108f0fec1f88ac2904b625c184462b9e0a0ddc76a4429885218ac3e344298c5634140d383ef0d4a1abc4128bd508522f9418889b30c3a33c41b2873b0e4a2d64c4b83e11e163af478e843304923a946269a5906e2047c1e6462b904a37fc3158825312e2d640d3861d19e20d947828ebb0856092447a8f1a8c57187c67c861d0c5633c2412c61f19f2187467881a706ca20943158f0508623baa412c1a707de1a94357897f06122f94214c9b11366069c1f786af0e7620941ff83cd34d62ac20d3c61d034e33c44238d05085219843a4861f19f22d64cb58cfe908f10a40d38b59108e198430f8cf90c3a33c4681875f2d2223d2423c429034e26cc30e8cf106ca1cec311872516b268f41b68c4d1bda514a214c61f034e33e430e8cf1085218ae3328d028853069c4d8861d19e23c9c2148d0516b218ac4238ebb049223d61f58c4c908f1874311989704c60f9c61484228c570d9478281a713661cec3928f1b1bda10dcd02836c8853069c30e8cf10d861d2421483cf28e623e4a2398250c56090c423861d19e20d9439d87252c2623d4626484788b21ab434e81c91e9238a428484eb198910a60d389b113663c6c1ea9a491979069e0d384291bfa3aac5978847312e0d9439d872507da0dc40df81c9027e68ac30e8f29138e0be4a474bd58c3e188c14b8278938f28e452e89c712be1d2442b4b2f9bfa10a41b286a50e721abc39d86230c42069ca438b2f1d2e37e45ea8eab084a3b04185820f01aa08440198141025d3b061b2861f26ae25fcd2c90369d570d946fe84290f8e3c2c1f2985a9bf337f46fc4e97b4562662737c13b009a1274a974df98cc237e2614c6af0d4a521c39c873b0c3e188c310935706d20c2c184842501aa084410795b6823f010431186210142047c0194bd58d4a1abc184897f1e4d2cbe1b283891e16211e6fe87c6834f069c2148e6f07ca2cbc30e8c2906ca188c131884717a90c9ea1d83269cdf069c6fe8c370c3a30a43a48bf910ae2cba6fec42907d62eeec2d8dfd0c3a2ecc30f8bbb06ca188c1318eab30e2198c33f8f049bfb616c30e83650c46098c7559871063e3b6c6ff83651bfa3c126ffd837252d25fe30f8623053609e2214c36512fe3bc478884290e4a0d9435286af0e761094211985b06da62ecc4b96931db910a64bf83651de237fc214838913326922214c73b0d5e0f2c7788dff0c3e1c94d15836d06de69ac9ab84289bff01440298e6e92ff1a744bf8dff133a4c4452e83e307b269744e34dff92fe37b66f68999168e0f4cd248c5e9bdb0f741e8895d34922db2522ce6d1cf21914738497f86ca1cec39293128853537473741a78c3e188c16d827d034e108c7638269305610a478883d3177510a630f862305b609f40d384231d8e09a41b28ef30712327c21483eb1bfd10a630f862305b609f40d384231d8e18741348ded303660aa0d3ce97034e625c21482690c3e18746f6873b0d5e0f2c1b283e5193e2eec423c38904923aaa214c73b0d5e069c1e583cf1d2e) (ReplayFast.packedGroup 6 0x3a3451d80b51d823a3c118861f1d325be47518e9b093a03fc989804f008a1ab439c873b0e4a1604ca189ad06e217240e5847d191602842ed97a2816b12c49898a2b1d1a1ce43929a5f114202d42c048a18aee228252cc3f709e128eea978e9c94573a8c02780450d5a187434e861f0c46188452c8e9d094a340c74982931b623944c4b943302de3a44b8f850701ee0264019810f0fd228ec0d38a2a9b63340c7498ea314b215dc74f8775312e5c7c1774a59809e011439c861d0c4212c407f84711df20a7c52c8087031636c277cc61f1d323a6c24e93131c2200dc30e86231d263be4c4b826326fe3a441a68e8f01de0b2c74a83691ca205bc09d88071bd93be674982930c3e3a6474d849d009a187431084b108e213749898e11114215dc728989702de3a44776c0ef11fd22864508ea08a8b03242a28ea4816b15dc728861d0c4211c426e8e11008a3bb440587f5105602dc05a80ef001a3a44b3799431d253bb6728804f2c1a39a4a7281ca9d9f4c4c2589a671d6e384474880ef0c3a188423884dd0aee5e6c7288e9302de02dc3f9880902760d3413089ac9d6f18743119a3d34bd396672c84709cbf3bb47a74e598d5a1a7408496ec9c9b188c310804f0132397a2a2cdff0a8a396408481892ef208b4726872d0e72187c10285af1d3314849c44e59896615dca1980450d5a1a7472c85069cbf394c0194e5982021a9435687390e76188c3108e4d009e02640198e5301be06e40979a510a51394e39c873b040a080409745459e9a180c7a343db8c3e013c0298e411c96392471b86451d3103266ff80c90a8a0f6a6dcc6df12ff1aecb4b45459bfe151430f850d27123c422a2cdff0a8a1ce4392858112fe12c428681890c3e4e243968d958b5e16ea63ac409027d30161bd95f8970f0594af849b388fa08b24bfc4b102120624989897f03fe08b24bfc05103120304022948f2652055c11645459bfe4c4c0608045136637fc2bb861f0a1a4e2479486ad0e72172439685ab018210a42ee89f687b7187c28693890a2e3a6a064cdff0c3a188406483db1d3612a423884dd0a8a4c4c7508e112bd607e47349a511143180c74f45458c3e4e2406086a50d5a14ba1edcdff0c3a18841ed84b1262611c426e85451c4257ac0ea8109114239c40bd822c91435e7c3f988092ce2583474181b71cb915162589313021203040228545113f015439687390e761ccc392948f02821604d2894948a8b0154aee847d833625fa1edc0c11bfe1a94356861f08fa37fc1ed80c10d5a1a94296861d0d5e1cec3118725131a4f3472e9a3d0372071ccdf8eb326ba3c541e5945287b703044c688a101821a9435686af0e76187430f88d10a5a3cdca6f943309ba06e40e399bf1d063c541e5889f0a8a367427883db170d227e6cb8b8507b6345a2a2c4a501d6198c2a2889f0ff207ccae248d18d4a1ab430f847c9143030435286ad0c3e3cc423ec52f271103260608dff290e11f445080c911a226360e193cc91a322840648f3d093a1ab423986a5018214b4357861f11a23c844c68bd530c23b3c18882e9180d26367908f3d01821a94357861d0c3e3b8c18682e5180a301c3318c0891a3397c35686a5018214b439d861f0c461c944c688d130c2365477c98971d6e0dc41a98c749b2b187c4f28045309e233a4c6cf3d008e03047718e59052226346ca8f3902e220043f48e73021e366e10394d69b2b061c356861d0d3a18842598d94931b3cf414886ad0c3a1a74310898d096606246cac4710a0e200408099a51ce5263677c8f3d0c3a187c79c87751b36069c6ca40c98e72187431087250962042423884dd019257ac0ea898d2e1e16024c6c0c90c3a1884258847109ba57ac0ea8109030208b2064d313008e38a424e8e531c2e03a414880c9131a05ec0ff9684931b4c4c70681b71c1620060b28db8819303a42589313008a383c0648e0d03d65d2c3fe8809102a2632064ce0f01260a44074849d0212011c0608051284605eca47810f023a382c3f4816f1c324db414f8e151c260b8c11880c92c7e20dc4004e53a62612c406080451ca6383c049943f2bbe017c06387fd101220544c68e0d00a2523c467811d1c3205bc70555dfa626389c08495df05b6696c70a82e91c3a2f94707943f01263834b48c5bf0b2e57b2729c4730e5a1a9435687391ca617240ff82030a661f0479655dfa62603040228e0f287e024c06687fd101220544c68e0d00a2523c087811d026a382aa1fc10903e207ac70e8be51c19394e08495dc914311cc25a88a101ca03a4729931334ce385a450c61d0c4212d423884dd08e622843f987fd2f3e394c084931334ce385ca1f80c90196024c0ea8e0f2bbb1ce4392822d036e56de0c48580a87f0b6c171999d1c29394e06095dc9143187431084b508e21374239804701821a9435688a103aa57acadb9313287d2636b0681171c165cd4aef48a19012187423980c10c462284005808b012657749898e0f036e06ec705979b027268f472948a1818211cc4c6861d0c4212d423884dd0c3e03243fd87f10162577408488a1045950fe404861d096a187c34194d504fe0a8470c8e1300765f64a1f8e0b2bbf15dc71255dd8d4a1ab4adbc52d1c461abc39d861d0c461c940dc99bf038e070cd1e83cb06e63c5c72f94531d6d263630e8621096a11c416d999d131a)) (q (ReplayFast.packedGroup 6 0x116435286af0c3e26cc51d87c1079a1f4409f80dd05b628fc76486271e5611e47578645112213c441b840904e128fe30e85df15e528ee10882f901b926ce05a861d0c3e39ac52286272e0a372a3e8c0db065620920c8c0b5007a187430f82310c4e1f440c88dca914312e4d33418383c6209404c804f007e4efc39c873b029604bc0e486230c3a602c08789b31d82017c03180e3016a060c070850d0a4228ec765844b0b2e22840a84a3b8e721cec0a5812f021e209402f80e314765bfc0a78f2906f65e7415185971de928ee03180611032204c40b882d103e223451d8a3f1d663c542df823102460f4c1e8824a947f5d9405a4a3b816a5d94741426d889611da0c1c8250132013c01f93bf0e721cec0a5812f05f209b408788251d82013c02f80e32dfe053c2c48eeb14760df41bd8f1f1de65cd41518183282e3c8a51dc10f1d8e3b2c1bc97351d863b44151979c84db209417c82db0392013c76086230c3a602c0308819106e28ec1368ec7085e3b12136c6230c3a602c01f806101c60df41bd8eaf1de608c4151979b030609b40438f270956191478f4a3b906e28ec2178eaf2bd23b1a51dcec52bd23ab24d9c8251d82017c03080e31d723b4c743823103ae26cc07082db05f23c941be8835906a053a4d9c14b00be018c05a850d0a424a5c79a81510896228640b888d08ed20964d98825009e00fc04c93bf027b02d422c87390e4a05042c240b59bfe02d451f813d13664c4c70f413d816a322c0b68039147e37fc09e84b3043a22844098e1717763d2451d8e4f031655642dd8ed30b1237b446a849d1cee694479a4a3b9c2e37fc09e80b50aee50cc26e8c8b1476389c6d88e87008a38b473b805129ca079c7244e2d83c602d2450cdff027a322c05a88072ea615dca1984dd1142583471693131c623c7473986131ced38c605a8e850c263a1a716c0b50c0e389a712c49d2c7522863f888071141387e51f80b501ea03cc7714d7d83be57aa51fca3b1bfe04f42bb943309ba02d46458e171c4e03b470f8f35147e35f47434e1f9bfe04f451d8e270d3a15dca1986ad0a0e1374259861f27123a64d28850d1c9239dc0fc95ea947f02d46ff813d1476385c71380ed096615dca199a671e92322c0b6803909ba127451f8e492f3e1fcc3f8962f1bda0a4c76995591e0128fe6ff813d096628ecd338e171e92389c64580b5008a013c76094e51da628fc73b4e178c0e02d26d8c0ed1afb5d4c681d5952f05322e6ff813d0aee02d43038e60947702d430680b51bfe4c4c3038f3a945712649c549ad893a4e2a4c6c0fd1c712346bd587e291435c94058489f82261fa2251c0511c3d04f605a8dff027a4c4c7a1413d827a37fc25a80b534ce128c77386111dd1128e09e8dff096a1a7430e862108e21ab428387390e4a16040a08145008a227c6ff813d096a187431084710e725514130869d0d5a141c4c684a3016a699c4d984dd0c3e5bec450930f11a25e6c21e8efc931b187430f827f0d05234646882c90c223ae2468d6fd11fe126c3088f348947263405a413d9bfe011439c872509464c4c2c08145028204f444fc6210c4601440198e5702b20574a4780d72f2504f625187392a8a1874311889f04c602d430f8dff2df64c3c46888a12dfa4c4c4c68dff262604f405a80e70c3a1884258847109ba187c311979f0fe61f9c13f9450913f128c39c87250b0205040a280b51bfe4c4c30f96fb261e23444c6889f016a03b401b861f1bfe12c4b7d930f2dfa1874310847109ba4c4c0228623009e03fc0198087011209fc4d649b381e603b470b49ad91421f8c3f880b1131b38943088e2691a33d1479984a71e6d22860ba81671ce9227e72386111c9115163a2950a89473d0c05a413d807600dc70940c981ea5c8205acdff0a8a02d4064813d038a1c9434e87a90f9911f606a822c827b3c4c07d8189027a08b2214c0990142074209ec04f008a15dc2da872d0d4a1abc3118621041208141008e4d1ca61f0401994791e5903265dd80b5019204f46ff43db86f257e209ec13d094611f4214804507b6015425488d113664c4c44f44a38e721c94adb43db885238b411681d5094601bc028805307b638bc71b9a652bf20dec1cc8e3a894710a41168e49008a1cb435286ad0e721abc39d87330e4a26cc71884a3038e662ca4a948f1c7e0f340ab87c10a6616fc09f81990bd21024d138d7c894738c47208e492866011435286ad0e721abc39d8e3d0796074498980bb1c8a14b49df812f040e38fc1d385bf0a1e345223ec6ad0e721722214c61d0c4201fc72c413d808a1a74392898d038a06dc9ff81c309621ea4214889f07b502d60648dff0e721c9471980b5096a04f4d339a6108fa3b3c2c0447d9bfe0324719813d016a12d4d228e931d220a3c74e80f71ca205bc01c86210c3a12d4238804f008a1ab434e862305360a847478e8d135a012c23e8e9f0a0e0264019810f026e202c406938b2e664de41bd9a511cd111f62d88f12827b187431080b5096a11c402780450d5a1a7431185771d3e11f474e8507094603e404c8033021e047409e81431cd24fc4130816b04fe0a9c14d82a51d1a3a4c7478e9100760dec11880f72b2111f6310861d016a15dc74f84b508e2137430f93131d325294d338e110d063a6c7498e911d6e09fc026849b02ee3bb205ac8a11456) (q (ReplayFast.packedGroup 6 0x5124510492d923e1f545288a5714b61d0c49393a711ee22b449689318ec626c2496c9990eb2010402287770ef216c41c385830e7a3a5a493c07500e6010c022807700f2198433697c52831247e3ea8a5114ae296c3a18043008a1764cd088f7115a247cbe28661300226c248fca5714a21374039807700f228dc344866d0aaa1f0c29e9302923b15fc48dd68d0b09245e03a8041008a01e448b855d114d245e02080450b0911ee23d899891bf157c020804511231d442c2483780ea010402280790afe4cf42dd47ad8f5a1422412c61928511f5641b88250faa64bc4968041008a15fc41287d5325e20dc03a801900f216c42dd855d301a246c0ac8917342666ac2d787631262249c239821f124624a43a286d92d751f5603a8041008a01e43ea4825904a224441b8041008a15fc03a80790b6216ecc8a995f125a106c48b9a131235209602080450ea2512410f8837104a247c50c89e1141e64544fa85b30ec267cc50a48258ea2087c41b8041008a237c4968923104a18643a2891b123a26ce2ae8584923b24742d985593236245a46fc0750082011403c9915114f16ec2bf4891906e01d403c893113e264542dd8a07112217bc50e4891808201142af97a93205221635e8798907f07bc7eb483b907626441c489aa906f0754412807500e6010401f804500ee01e42bf83a1106e08b42dd855d0b0a1d441f681d290770e441c98980906f0104022875934561cf42c248318e421cbc2c2482580ea010402280792ade1f56390872f0ee216ec2c147d1a26e3fec86e47cfa2da471c31391b28f5f0ae446f47ad8992154a357c0db2bfe5b0a33cc9bb043e270a315c9a7043e26ba140c281335918a636186cb1299185e4d189eb0716261a2c9c9af132e0e2c52a453181160394785994c88f7295c4d8983b048a0d044e2445f8c324f2c41d9484881b536c3bf43a9891a16ba17bc5df139509c64cc85df131109beabe83d7107d087e3a799f8832312a4cea411f81fe047a0c1c1ad069260c208fc4ab0a42154a064c2f70661018e2b885790e7d015e1a990a8802b02d422c9a528003018c05a80ed01ce2094000970d1c1222847608e291c2a025c710844b0c8a005470680571c1e045c0eb80c908f614c4b7f40c9812e165c7104057816a025c710844b023e382c0f185972f2a235200ac0ed00022094b8688a11c52039c7048ec11c2a025c710864500ae013ca72801480af02d430e861f008628943138e12802b005402084a3000203b441280e71c123b0470a970d114238a404b8e210c8a02d430e861f312e384c31380570422087c57e40579c1e1cb435286af0e76187430f8e1d079a076c2788afd01aa1f0481b8c22802b03b40008e0f104a039c7048ec11c2a5c344508e29012e388432280e3016a1cb435286af0e76187430f98971c26189c00a8a3b1c3a0f3427887c118ea33a200ac00101da20940738e091d8238547098231016a5c344508e291c16044c04b8e210c8a112c02b8063007a009c04480c91c3a076c00a87d51126208c23c847b0bde0652064c0b5114238a470986271c161cec30e87250422535c70c837103ba0d4c54a40018002032405a8459151100064128bd501ce00040c881831c8202d441288a11c96188c30e980b1c6a189c71b86453012391c725861d0c3e38ec3ba8de88323039c00081831c8202d441288a11c96188c30e980b1c6a189c01f80e30c3e12dc0c88e2f17aa38dc3228a27282a38ec1bd8ce8832312dc05a80e70002060c720844b104a228472586230c3a602c71a8627007e018c071805102fe50540438e3b052e38dc3228191110a11720c8c23100c6018441b882d114e09bcb96838b0cf1060e05a88251142039c0008e4b0c461874c058e350c4e038c77584ab00aa02d422c87390e4a060cd28857c830700fc10e872d0e72187471785a903c6505471d8bd51c6e0dec553821303363b6a04bc521075100060008725016a116402789930e721612000c04f007e02649df88251d822284311861d3016015c071872d0e76187c0c180012802038416d82f911ba025c1d4819104e2640c7548eb31d5e04fc3228a588323043c05a86ad0e72187c7338e6b1cda39c45228231089658fc27885cf032220c21d4c61f0c423f02138c0b5012e189c04c80e3000203844129401009e00fc9df8ec10e5a1ce439d861d0c3e1c94251815731ee640c775813f04e2395472e8d7f0c8a372a138c0b50c4e013c01f8099277e043c02f806301c602fc26e964908be02d204bc8250132038c00080e105f20b6c0c1804f007e4efc0878ec11142188c30e980b00be018473c8ed51d763c9c2518e63081a04dc402882f2bd269b431540018306013c01f8099277e043c4128ec11142188c30e980b00ae017c031806101c602d401e872d0d4a185c286852104e23cdc73c8ed51d123aec703844b094628ec0ee82311cc61f04793813f0f5a1ebc2068137100a202c444881d0f9e20ac23b8097012a0004b9685930be22304314812307521fb2206c6230c3a602cc04961284e3188c412861d301602640c1850d0a42038c20681dd04e1103676080b50e5a1a94357873b0c3e39f473d8e671d0611e41188a3b0c8a22443e083cd1cfe13c441b813f081a58fa138c623104a1874c0588a10132060c28685210e761c94396873931ee3b0403080e3016a) (ReplayFast.packedGroup 6 0x1afc37584bf00e601e403a84dd0a9e087c00b82c501c2006c03b88f911e2227445d87070e06198441d85191c8611cccbf991905ba09dc809483b8a721afc162801b00ee0b7c171997f04ea3b3203ac075043f087c528891d14b60b144be89312c4223e445d97990cc2010c022883b2f8a28da41dc21f058a25f448e8a5b2c4223e4420981d12b901d61628075126224744bd893b121e20ec111962111f61f7cd18896280eb01d418e883a927720ec03a891d058a24ec18e897a927724ec41d86f312621af44a682c512f226ac4a489be929b24c43a58781058a010c022807700f2104420e993f14961c843ad876f140628643438a3d12f226ac2ac863d0c360cdc13488d7145a22cc9e04949880a55e249dc9310e8e20ec03a891d058a006c03b831d072625ecb1088f7115a63344b9827512c631bcc53483b80ea0b149f1895087470d4c8b2407580ee01d41d182c500e60cc448e883b0f9a4902498c91d058a265c4b0898f13020fe44a4883b2d4a24ea496c275314d245e19c97392e06675a46fc21f058a25f43308665314e25ca421d24b1f420b348f14741858a4f8c18e89368cf31aecc55462b856a68fa270c74d2ae509c616282b5056224da02bc05725020d54851421f91be138410f82711086245a138c21f09c2237c3a0895111ca24c44c7421f89c2237c10f874104e259fc3158679129a2394498898a8c571d04270967f04e229dc31544e180ee01e446f821f0d121d041778a2d125a28f427093b30ece280cac085e913d5138646f821f145a1d04482884109c226fc4ab981d132224c61f3996289c30bbc3a0831d11be087c51682c500e601dc1988043008a1aec48288bb30ca685448088651082186415a9739338a2644cb18957079e1e7c27082d4925b1aec20086e927f24edc3b249178eba1d044de898f09c60f5c4a848df84e229343a0831d04e229544ad875d04e229343a086e92cfe23949d98a31132e24143ac88bb114f010c022990d0c7a1ae4c14461789d24962271c3392665138625e803f008a142445384e309c2185a453c3eb1309210e1f59962906f0d4c84e474184e20b144bd88df0bbe25ba02bc34f00ad18ee02180450c7509c642187910f5601cc03c827109ba15543e182f78bb214f4980427184e20104022857f0b62210c48b89d50eaa1d744e799f3139220dc17b427190861b6c3c887ab00e600fc021804500ee01e499b85030a6a154ca8887c3122e1a243a0875904e2229c35e804100861c0c864920311960d543ed9a42908724b44c7874b108652b44789317058a25d420989a8925b0bbc3ac88430f56010c02289a70cc25f142f48a290bca24c44f348638b624c7a421c951058a010402188430eb225d44e8933714521d2443189bd268a0d041e79a2b062a10044964843858a010c4ba89d1131e0ab499b83df266a0c544218a2892931d0c3a58990927f145caf5492d870e51a248fc3fd063e4c64c19480180860114368863e8fab1b6c3824617808a496a2c9c6130e0d11ee0248800873f1b6c9e193b730650b163ea839f123e0b1423d807500e601040228079134229dc4da8927130a24744eb85930baa15fc4e585bb32e606acc754593866e0e2c3a2955d127d0e7e48e892d12921984162891f0cca0e7c03a8041008a01e42bf88370b765604508439f858a247c4a487d500e601e42a6839f123e11ec2f489a3124e29dc4db439f88f601d40218077130e185c4ad89f1049214dc1cf859323d5185e23d955111f223dca2388510bd2250c1f1932f1346185c19b8a2e930f17a44c34949925a11ec48f82c5129217a44f0894311be27c42ec89a731861d641248986929324b448f82c508f620dc4a489a514ee26e449389892afa5a24c004927868260ea48fc47b0f5624743e387d5123a29544ea85d90086480416289570492249c4c842c593321f5423d87ab0f0601cc01f8043008a01e448f8a2d13aa087c3aa863f0f861ae41778555058a255a48fc91f0eaa245a162c6db0a7a3ef48fe92df1e7e1c0c27082c53059269e3ae8041008a1d0caa888f7115a1ddca5085b10b06157c2ae85df13e92666330804500865f14516891f8faa273c48f891d1461247e4a6847b2aa223ec3ef891f06260f844d383fd12470e4421f491f88f617a44f185ed134e248c53b93ab13751f5623d87ab123a1f1c23d87d5114e247a496c5df08f5229e453866100864cdc3d58837125a17c449889f9145256043338a2492631984336866513fe56046cc492d942a19b450748a78cc2010c99b80750082011403c8a2d123e069c51e9581114d247e039803f008a01e42a985028fab01dc03c8043266e1a2448e807500e6010401f80450faa29542bf8503261616ec2a985d5267a28623eac04300ee01e499b868924060104864891d08f61d7448f8a4d14521b0c3ea898f124f1d6448b491f923a249c48b87590b26247a493c37508f5247e03a8077073e4ab23eac74306aa0d4cd07447b8082010c03b80790faa295c528892708f6276c99b8a370d121d14496891d14b6245c3ac89990f864324901835506a6573ca39491d80ea010402280790ea2247223dc7d514a201dc03c891f043e1a2452b892708f60d3452b8075007e011403b89b1073e0e2c9498fa709d64aa223dc7d508f524b63ea893114ad247e3ea8041008a247c4cc8759125a)))) (q (q (ReplayFast.packedGroup 6 0x65c21e4c19f083a0f224d1c30f2e7d235e30c874d066e235a4d0c017096e50420fbd44f03ee0794874499f82d2053a02cc03900b1249e02689269153061c45447e187a61f822e8c73d0ba1266601d941e932f1d8ccdb49918e96557241dc04d1075263e3c7952884df0ac4137498b87ae61ba4c4c05106c9211e1fe8846930f03ecad944538d52114a4c2c4c928c506be0d7992a91631d0c4584405880a63e24c0c75926bd142e0b2850a92fb044cb8e426d892e09b201fc4d5007d25ee1f096cc80cf039c0334567883a292a1d9c567076525e6072994c92eb1d64a9049738eb25a0a1b6c75906d925c610096ea92df1d1cc8e496b87e260ba4b4c6a9333d16b61f285ac92cf1d1cc5a49638b12587a4b0c7732d81257619c99d692b71e04c7049578e9a35ea4a8c7452d7925363c298de92931d1cc8442d38d820b4a4a1c7472d5524f63a3957a9277634cc6349378eba5a52498c745304524b61fe982681531ab40544929807a5d6241cc2871071220600b84bb054a509a00cc4e711021fcc0588003001e0062493c0f5145511de0fc81650222165c23b9708924762541ea83e114c907a60f491af03fa40120f4c1e903ce40d248ec7db10ca0ce4b3e86910755101e00b8406921f06fc2c249098446092a46fc3e90cad14b634d86a10a592346367961a918705d40b9877a88eb29c4534847514d50dc63ac8370915356fc11648a78a12141c25880ff0aa5228e1658ebc913b005c692483b893a01d2416c03711a1206e0eb815088ef1ffc44680c7001e11da22ec44b092e1172400c44b2edd1f9601b80e50fb11d0607680f51f791c763c783412dc51c5e03f807d0d0d1bae00b868126a11a3e06d86f70832538231dc0170dee1dcc244865f33ee230c13993dd2922055c2d74629896e598a249c0ed2f05117e0bf85990b750dce01c80371eb50dbe35d87610b6667c21abc7610b665b12196c8ad10b61d8c1c5980106fe1984c4d42e781421a3a162c16f113d09de3a683d7056209bc6bd8431115109c615883d33281092e1e996a3072658b210fc3370716138209bc137235e10c48ce4137887a64ca061c0ff2c2901e6ad7941b2d3501de10694d880eb00ecacc40738eb20d141b9404582f6010e0929784808305ac0a8403f8576036405540359146154438e401d802e0144a20401b802e05243ac836f2d061cf49fd4019807a139c24f94e8802f0b1401a801912e2005c4bc4019806a0b144bc80190e920b1401a896300ee006c13a807312ce237c50588e32ffd005e00c803f00e60b1401a896707aa005c021804510361ae400e827100f25cda01fc073058a00d44b383f112c500d601a807300ea24f201ac07512ae00fc03a8909006900fe00c80170086011435c881b0c5100d600c874307e60f5415a8075002e0d34020803f006a010cb9b940b11ee23c447d8079115a15443ef831b06320eac19a8717067a0cfcd15838708821de43bd84a702ea4e2c3f287e3101620b43f8813704965c4c7ae407580e601d41f983f9133d01d603a831500320f8403980c3137651a44cf8391137d030e03a82ad062a00641f086cb00f25cdca398a2c80f3005c47888fb0aa21f7c1d5843f066a0e1cd15407580f20fcc03a40798086011400b87590c7a198440082ad062a00641f086cb00e61e044de89b50dbe229cb6f88cb0e1e1f6c41e8da12d621e6203ac01900ea01e442b89a880f300643a182ee80eb010c02280170eb218f4330831500320f8436f88a72dbe232c38899e280e7249c00b401d858a4f8c3a089508033005c3ac80410086518448e89c300320f4c4ad4019923a295448e89c3135e0064162897b056a50242a88873080a248a00cc91d058a25ec18a895a802f2474162801b00ee087c03c82770cc2005c52689d70c7628c4331892d1481005e03c801700ea27244e882c512d21af400c8930802f09dc33082c500ea24c431d8629002e254449b89430033588447c88bb32b9005e498874b058a01d400b897512d61b7429d97b4802f1e0413b86610c7618a449883e3002e1b7c3a580752f6a604429d89e2802f0ab413b86610c760b1403980770662005c03a80e11262006400d801d008630bc51486eb27c6092422f9007098a030c50a993d125109de03c8931008609dc17389d112a2516499b8a2885cf09dc03c8931123a010c17389d712b6516499b8a3085cf3464b104277858a01d4498891d12f625d44b586bd343e588203cc075058a01e44b589e70dbe24744f886c91262588418e88f9117614f4383407980f20b144ba86dd126224744bd874b0a725ed449b407984ee14dc03982c500ee0cb403c807509ba153c00b80e1126200fc1ab831705ce0b242498f5486af1b341568073058a01dc19686eb097e01e403a84dd0a9e24c448e804100863b9484a91df1dc20d5c1aa839d311a232c47c87070f2a293213bc91d12a209dc4ad4493858a010401f801b00863d847c48f9906a60b8c24942e7923a293436489310e961e04375807300f201d426e854f043e005c16280e1007e010c0228eb523f240247c480c309d624a4a5588f911e26384cc882e7137a10748fb45198d7e0b9417393e732fe232213bc5390d7e01cc03c807509ba153c4988041008601143c0874b04ee1e543c9851909d647e41aa90b28a33010401f80431ec20d547c442778a72) (q (ReplayFast.packedGroup 6 0x38b6289850f207126be145828f23c5210e42194a3135d1c4e7e990b90a2e42947e9906520ba42340b487129c530e449864e21887610f493e4e1f8f0e0ad436f982d321d38761c8891e9c33118c0194e178cfe12bc9c4984c9c2b119c31e4e1389621552707c6672db538362d9896e9c1753040a74e0981b61bdc20f94cc913b061c084889c9c0f09b443e88a50c02174cb9e4dff8aba16dc2c14dfd809e2842614c0e508ed0946285880b0fea20ac129825100c230a24e7c55d139e08fc39f4db3846e09726d8c7290e7a15f26d0c0a1014e0c3213cc17f0532102c13c938f2fe219626ccc0392c0d362641788891bf9361e25c855291b70fcc1e888da9aff3fa489a81df219935ee39f8d2598ea1ada637c02918dd346611e82789a0f0ce419d8c4c980f5334067c0cf010a1552374c6e916c22c8c6038b50967f2c5c59f8b31080a2cca389c37b0e2518d631a96ac98eb08fc1608c6f804e0d2a603c2b527452ffe9eb823b2de12f56029829b010d1ba636d86e916512e7e11c8262936b26d45cf4bb38dbe1b7436c8c06915f1384457932e97630b343138752975f561c5d6c53d0a76341a5d5d14d22c21c048b14b9fa3e60b247d54b93995e178c6564b85970a17b42f385e11b652e165c28afb0bb62bc25c2c5e50bbe2b9a5bad04112f23ef25b1c03d007600dc7c34b538ed20dfa59ec37b29852c962f685e90bca2b5a537cd892869296e8c9916906a641b2525cc53066e32c24d4ccbd066e317a3a9c753173e26a45b189e7835624d23a9c7530bbe2eca4d4c75318de2eca1ecc74b07b2605a26bc4d709b200ca4a7c34304bd23d611f86b6849b0934afa960c87cf0f9c52d48e7831a24d23d7c9c931c51d4e3a98b630f5e2c945d68baf11ce2cf44f38b9f0bc229bc20e8bdf1756621c5a948e791ce1d4c5b1894f13ea63ec5cf85e114dd239e3a98b631352239c59e83412ada0f9415e95e091cf2ec41ef87af164a292c53783ff04462ec447a88e710ea11041c98bae949726a43a98b63033e63ec59e875316c668ec3d78b25175e2f7c1c98bab07362d4c13e83f9242126a64f38b9f0ea62d8c63a894f0f6a10745a98a6f16ea17cc59e8b930aba26a24f3c75316c6253c4f38a6f0bd652cc5c247af8ea62d8c5258b9f0f5e1d4c5b1894f14962e7c4f38a6f16a62dd4c7f8b3c96eb2ec41fd822307be23d4d1888e710e9292e3c2875316c60ae420d8baf2ade2f7c5a9877117562e4c30d85b30ab225bcab68b3c8ea71d4c1f88b528ea72ebc63a87532ca62e7c2ed85dd17262e14c8a8a4b164a2eb45d58b53056a1b7c18e93d706761d8c1c8826710b91d4e53787530bc22e7a3a9c7530bce2e4a3a9c2230ea62ffc592997b175a2f545ba475387a20f5459e8753176133a63a196d8991758b4ac948e790ca1f6c473879698eb02cc5d64c6f96a629dc5d748e78bb217545ba8b9f267e59ec0c688e716c52ef619c83d1075529562ec8a5494972ebc6378bad0cce31d45d88c8b10ee23345258b75177a0f44c5c8b3c977b33a45de8b2499d364545378b5307226412645c6670ebe1b6445a88ad0c8e11cc2ae99070b621df41c88b5298eb0f54ab8973698df2eb447c88f7117631bc3338bae98df2ebc456875f17e22cf4a8d8bb1149662e45ba4bffb22a29bc99e85eb17092f5635f853d0fa52ef6c0398b907d22cf45d6980516c52d9639f857d08b202d254ad7b32dc92a2698f95272b25296ed1b938484ef0ce413b41ad869206b41e34a59978214f45bf4a5787161d8c3bd47b18d7e14f438544df8db60ac418f83f707a61ec438c95e31192137a52ac3fd0ed20f5419d892d2ff223c49b34a51810654e2526c2a1054e0dc2525c6bf0a7a67aa412c217043608a40ae405986722092003d9b90b010016046819280070024003800500060164b004a4581ca5c42520c03701de4e2a51fc6bf1176137c4604a3d83e214c248ec3d9123928ee5de9338946f045c0f58194906b0c7c18a8bfe80170a0c41987fd018a002c00688349463045c2c7881a8e330ac436d831f32da611a2ebc3f30e31171e26093a70bae171a38cc3d50e3105560aa8a2da6825dda515c09f017d236e221944d11b51f8625c85548e9b1d3412487e11316257421a995b10991c7e3c2871e945328a48de860f237128a6308861525d1289e368878f0d6e0afc2328032944b00dc01d831f05a1153e258854e93530f944d449a78ad6280a361c3f3315118be361862f134d28861fe8764943b66ccbef4749818a40e2317d443007600f43a4862e943321ac47d85d50f312856018823709fe11c2251c37b31a1005e00b84a29423005ca0b4a0f802e69222dac0170b69281e00b93c89407005cc7a49ff802e5fea205c017081527e600b8b6493eb005cc8849f1802e64b24f5c0172d8d279e00b96e693c7005cc31456d802e15b24f0c0172845276e00b97be93af005cbe449d5802e50524e8c0172a29273e00b93489397005ca4949c9802e4fea4e2c01723d1270e00b948e937f005ca1348cf802e233a4dec01727b9132e00b84ca9377005c87749b9802e4efa4dbc01726d900ce00b8032810f005c0434617936e185c93484e724b5185e2758616936f3e747cc84e51f2d26d616582c71f1126c61648998935f3ebc16491f493571ce46c380b49353005cd248974934f1d249d249a58f16) (ReplayFast.packedGroup 6 0x1dd4084805d0df21c040a495452c9615fc39e84590962384c1b88553286e4dfcbaa831f0ea6198c4bf8bb69ceb1dd4733ce691ce12906077831f2e211dd621e805d0eea1c049b18e691cf12226aa2873d0f9a0facab447759bda05bc1a6813b100a222421e805d0292398c1f58e67064a0d340b7813b10161dd43fa8a410ade1f347c191d3236e13ac73a4e7b894211ea520c16f069a04ec40587f50eb216143e68f83063e02bc05b808b09ba40144acc0ff1c251dd614887cd1f06473c253877514820c7c4ac4e679cc60fac3ac814913565814082857f0b0a12dc39a873d0e5e15842ae85550aa60dc4a1b850d1cce4dfc3e4917b2c1e46dc23c91c09cf310dc8d04e75863e02da736c12502b90a5608482949bdb0c940a4805d0e0239d41f58ded0f9a42fa6f6ce6d1cea06ec0e3805d052205240848e791ece419401b808d1cf61cf42ae83712ef215fc8618e1302ee129c26e943701624dfc3f88ded211939ee01b810902921d64aa28585000e06247098553045a137428681d5016257ac3f98fd30a42081485c905d02d258ba73cce691ceb39b402e8701029239c421b90a69ce762e432b97f69ce355a439e954503121d640a480070b0a1cc40849605045a15540e8819d003633ec2dd4e6d829210f402e90790e0241c4735ce631cd30fac3e64e67820a15542a9943701761bcc7238237137601bc12f4e65868a05243ac8585135613e4be689c89cc755a439e8636852b155470982949cc3181c82c4e5f82921d64a1885808c6f05243ac81d32c0a1612240c6072175017602e84812336181c954448189020fac02e843d0f9a47522c1c1050aa9120602e84812336121621d9280890301748d14295896e160a0f6c7cd0f965ebc988405d82920d340f6805d21460a540e381bb1f4e454495480ef0226023409c880b0fea5e0cbaf84dd09d24a4c94f81091c250a560a490a300a655a41b592810e621cf49c6829526ae12044198659221a3e9c16580ef1c6e0224045808d13ae40a48a884852975017602e81490c6e0fac0e381bb1cbe583440587f5063e398475e87cd22c539860e383eb0f9a3f1a72fcf6520c64314077831f12e7045c916463780ba07b402981492ad225cc1b587310e7a0d0c9c6829526ae5a8432c88330c6e0c1472f960d10161fd418f8325086e3eb4755902e9cbf10dc85446378626052472f8e612c1a202c3fa831f086218da419c1490eb2001c4194e61886242ba72fc1490eb236842c2844f006518de7d88ebd22b101760f698c9062605243ac834d00ba18dc0b7813b10161fd473083eb038e06ec18f8e631cbe3dc475e90d49cc7109410387c9226539860a48481086e444a419d7432a8918de7318e651cce416a02ec1ed069a01740b7813b100a1fe418e8325086210dc88c8f2725624b6c0bd8df903763964819915903aa5ca2251c65726fd0176029831302921d64732905b215e05ec6fc8fd105ca12040e381bb1eca418c51e82c921020a549ab96a106be4dfc02e96e30c6e11b44ff815e890305ec029897306d605640ae829526ae5a8411596b30902021a0f6d8c9062605241a682851cc2128c85192172c1a201440587f90fea07b4946883308420b6c18f8e69038e06ec7d38ebd22a139a60a490a32c1a20143fc95690e7a39a408480fb253e5f8c8144e69845a0624aa24833840608248a8969b205107b61be8e6931a24a040f681bb22a1128e730834d02d220ccb068111100a204418f8325086e39ac1bd84a30bce054a735d21b038e06ec7c89143011a38da419ce6102d20c4c142814921160dec18f831d064a10dc85481c703763d94831808d015e1fcc0f788329cd35834402882f06fa0b84c68826b03da00348a881b91f4e0b2c0778e369cc305247308e632146416c0bd8431215e43241038e589cc363241a68e6b1cc239a2735c325063e0d34218816f086e04ec402880b0ff21fd47358e6d2226071c0dd8f712e224352736c3131cda39c26fcc17b01f637e2738c17b0f1648847938e7103aa08140ff90332faa4562738c15f02b21dc41a293949cdb081c0bd8e5f02b20fac4b94e5f8f161d640bd820702be05643b89a1d28061f34b358e5f260539aec648e6b084a081c3e591329cd71f2c96d4e698eb23c14783928d221a399e0bd8207084a057c0ac87712cd5398618f842d064a4a040e381bb1f4e4544b8881131cbb1fcc40481389cb31d640ac815f068a158c4d287ca88b741dc23d90e6801305b4ba9889f10160024441845a9caf5e1c2dd4e5591aa5694b064e53895a582a728c11d02f1141634e86ad0a09200e288974f100609b2726c20729b9392e02580471fe90a161428e4b05220a0c90b4e4b850a4814143923e850b0a14149828f2419391eb0c80be9c8b05fc2054e43852663a2720d557006538fe3a786cf30b252f22e8c3490ba138f6177853d0a763552206c74307be0e4c20697369c77433c89b81df1fd51f463e881f103b607b47eb47d18fa207640eb8fde80170b8c0054e3983ba20fe71c81f3107d38e67f381f92195143e35480aa88ef126428784769c6f545c0574e3582de1fa2719d11f220e415488e8f6f21a644940b784eb101d30a628b8c2880f3421c84a907d1ec23f3c8309055059201e2718ce311c663f142728fb49c67139c27492e29c634b7c7de84eb260138be811851124c9))) (q (ReplayFast.packedGroup 6 0x1ebe14887af20ba430c8418f67009205acd37417dae76261c7f640778212061c25889b7069a01dc4cc880510223a0c0be80e901de3d5a741c10926b207542a989872e761f247574e5f8276142c0b8912c936319b43318bb691ff3dcc74f8fb882fb2664405882b100a1fe447f84dd02fa11c4144862504a65cb41648f90933304ec2858171225523fe402880b0ff21fd40be849b05123a6224dc2c9016d05f680590ed227e5a6c8ec4077a0b643047b29081211642dc0b580ef0592126c4cc40118036066c1b183eb062605241a687cd00ee41e44d880110a3e0a4487491731f065dec024816501de0944065c66f1b3100464d881490036066c1f5817d0f9a01dc83c836306260d3472f91d5052240148b98f832ef603a404580af0fe620244148011027101de00d819b07d623fc0be818b096e1f341b1834d01e626c4741803902da04ec405807701fe37f42908e8904fe26b430392f480ef3a0c1a6816d0276202c01c807701e6006c0cd83eb11fe05f43e6850d01960a4402d938b0cde61fc25b8555286e3aa618f8752819705b409d88050ff203cc74780ca9d130d340b6813b10161fd42aa84dd1f8e480c16495749d0726c403b801b03360fac47f817d031612dc3e6850d06ba0d8c1f281490eb23a0c2dd89ab0aba2694ae98ea89d0703cc82e90831fa63d9c0ef808b05923aca4d8c01b02fa062c25b814912371d64b02891a80ef006c0cd83eb02fa1f340a489b10626072c03b8607299d397e25b814908be072c10581251cbd26c625b81490eb2581422f858481970c74065904a82fb05f403d807d0742006a0bec17d1b7a006a245c0471fc105f600d88ff0292066c75d817d2d020d741b183e507d61d641a685550b0226acb25857f039613e43e689b109163a0c09d880b0a3e473c87491731f0603bcb98451f9f0203bc755448b8aaa1cd43e6855d0ac250dc26e834d0a3e1484245451f869a05b409d880b01e600e42aa87591d2e3a2428f95a32c1e597c9ba82189d5f44cc46a93090b224bda4d8c55d0ac6592c2aa84c909ba14341a6907901e63b0402780a10a42148c75a89bb036a3abc3d7823b041e26c2760cf6720ba35f47e9417d82fa05243ac8581039615747364ebbac0a15fa75bc0e901de3d4275ac5630ac2013c0508521036a26ec32c8dc12a960902759cf0b2eed23fe00d88ff096e61fc2a941538222054a74bc607261523fe2a5943709ba006c0cd836302920d34aa2857f0ac6157425896052a06154c03d80e302ba3a5c47f4e638c0e3f0a47fc149003655142b1855d00f6057407183631cc6419c82790731eb641dc14682c90092129c0b588fe9cc705241f587cd2186184486349b19cc63acc3088f6320fe26c48444eb3886a42b2757d0c50c224302755d17121ce3e0414482c90fee11ea754c43521613a7e24e847a891703cc0b68e9f02760c7c4058fc70fea55d222ad503091611542c24e9780723a5c1488e9f1d0604ec40589ad2376437cb98916a9d3f0a4401c816d02760c7c40587530fea26b4337957508f63db274bce9f22e2439c8df91cd05123a5a74fc16d02760c7c191880b0fea55d474ccfbf1f6e3dc474bc49b08f53a4ec8180e09d2305f47364e8fa266077c8254e898522016c4d6938b094e4bc2742c08b1c6d08d64eb8033046a638a741c17102ca438a731c16702ea415a3d7c4a7093a42d2214d36f239a46fc24d845a8337006c0a48429030e042473581d11cc612dc2aa9359033a066cbbc855d074201bc14f87ae9cff432472b91329cc7052408481872a8a15fc39e84b11cc6384a49cc31f063a24e2735c109030e05243ac8e6b096e1554b0294370b0a1cf4c7195e1053e008cba14e6b829255142bf873d0962638c14f97612bed399e08481490eb2399c7358e129ccf15fc2c284b70aba4ca2214c01b0292074c0828429096e062c31b85550e7a398ea1b98e32bc20a7c01180868eeb475421d92ca885305240e981cd013657dc2bf405d841a50c200dc77500ba1c0473192a11cd2017438087751cc6052473380e301d203bc8128fa3009e10a400d80be9ccf398c3ba805d0e0249f4ab492a11112399c0c48149213e39fc7d181d1059610b494382032cea08b488380fb1c6e022c8124e7f8eb20524ab4873d000e16140808e7d9ce61f32733c05d0e021dd4731929d0c0e46524d6c04d1359398e3ba8149069a398c0848e67214a4aac73881c703763ea48a980ef0226023409c880b0fea02c4baf84dd1c264a52733ce671cc539aec5c87cc9cc71dd402e829102920d347318e6b233a429495580f302da04ec40587f50c224a9c25b831f1cfa3ea4aba80af09ba022c2aa80ff205539f6b02810503824a542aa9153094213740044e758c0e3e926f6c0f301de3dea520c70106263ef496188a317551dd63ba8ded02de0d3409d880b0fea20143fc805d0e020c4c0a48e751482062418f831d064a10c421b8e7d1cfe0fac0dd87cd17565c447de4e7f83a24abc7d58203015e08b404595a89cfb071c0dc8101255e4554116820903aa5ca48164a419cea1dd46f6816f069a04ec40587f500ba1c04189954511121cf4ab481c703763ef45208baa9ceb1dd46f6816f069a04ec40587f5100a1fe40848e71038e39d473e84b7031215542a9822d09ba14340ea831f063a0c9421880b701963ecc1048f589cfb) (q (ReplayFast.packedGroup 6 0x26ac00188a309760074cfa86612c120dc439b87310fee3a14be180b90dd228ac37b831f10c2296429e8e9106ea2df23fbc7f70cfe200499547f78de21fda741c3450eae3a0c4e44e9196f614e45c54e898e621cdc344868708ce1bc4520809f13ad3a163ab81291d0701bc3444e5982525842722d09f1f46409474291069b3342948878fa91d0a40aa47fc31311fd290637898da945330cc18f831d06ea2caa4e3c423026d0046001814900220daa47fd45f087610dc8ce48a380060524aa2873d06e258242bf4861a54210f48e4480180de119c4eb47f78e6212d4c6d89d7089e119ca79865e803b39a400e46e98c621b522c3c31f063a590a051c04f014608dc4dd44ed965a1af43cc88f911320c7c18e8b1d164614f427642799f92417c0ef904c814b0aec052830a803b000c13c801c88c303a47fe4279826621840cdc8d10f9904ce0a495450afe1cf4b0498e282530d1439e80bb139102de3438df5010d0076734801c80e7441c21e90e0803b000c00dc1492ad20dac39e814900231d64006d6090b09000e1898149069a006c008800d03362eac001801d0e0242fc7de811301de04e440587f514825c441b19562803b0d347e390c901de044c09c880b0fea5c4445182c924060d8c965400380220034189819b1756006c001818702920d340e38101003a1c0414890bf0072044c09c880b105601cc8948165016e04a414f840b08c24bb2094d2c3217e1d64c7187f723f902de00e87010292066c00890bf00e644a40248039052200341898bab069a4bf42538325026501ce1a6801d0e0205240cd8011217e00341898bab022604e4405882b0006071c080801b00a202dc039829f025220ca039d2c3217e638c039827923f900760018101038e0044006831303362eac00d818702920d3486481130272202c41588830b0e007498180f7261644cc47f829f08164bdc24c880108f64b9414184b30dd123fe96590c90eb2638c90187f78e7a0b1cb8c80070dd326dc918401d8b0e0d340a480110336432400683131756044c09c880b110620ac0018101038e006c0c380510dd24c2c00e87f7053e5d0c72284b325ee200497247f7a5964324c718073240609e61a182c72e3209e4918401d892a126424f801d136e4bdc972829f0b3a5d5c03997f08dd300440cd93028b0f00440cd949a88c30c944d6435db172195c05f802904bd066e0cd800d029239a40e8419b800605243ac81c702021f34c5c8657017e00a4af0873d0b0a001c73940cb80aa12a404340b7830e5c04aa240658aba0572006c01b0006061c0088149037606e400680b70e020a4485f8fbd258603bc1658043225211ec71b8495093a19bc04592ed00ca410402a91fd01f60a7c04340b7869a3f1c86480ef26064c2c96584e9059602dc3f988090a1604e4899810f2f09003600181b90376006c0c3801101960034380819b0f9a1f2cc5c835d01c603a4077935904023d521aec65705221c0418f87530cde19b4331847b16f62edc7b7912509d664640c8911c833700343808003037206ec0088149214e42ec7b082cb0f9a1f2cc5c86570ea619b43318b7b176e13acc8c819121650036001801b030e032c008819b001a03dc11a832304a7150423d42358c0a44ba006c19b037206ec0c381490eb20d347dd92c125fe032c07782cb224e583471b880b0112003404587f51056161c81f80b723f6013c07d84eb053e021c96e8495000e118423d8563046a0a0c914419b8292431430290bc81971d640a489ab03fe3962001c01106ba0c4c0018bab26ca03cc0cd801b02920d340658701052242fc47f89c725da201440587f910561ba41b191fd0fee44a423d866f063e094a3fbc59d063a10d403392d120820844b6846e980220d7437440cb94524d92001c01106ba4d94079801b062605241a68d990fee1c0414890bf1f7a05b409d880b10563a0c1b191fd2ac6094c00180ca9d0705240e947f7a6ca0d3437483630fed3666008835d03821ba2514d3030c264c2a3fbc0f31f8e43240b6831f0646000c6cc87f724051ba6374936486bb28a41ae4e6f8f1605743da966a945328a43d74e5f8c0e4bfa715c29f31c528a604d801b0f9a62e4c3f80be885303bc23d419b802210a40cd87af82921dd673481d28dd31dd4380843b2585066e008819b08534d94374870125fa1844980419b83360d760a48e690399066e0a481c1013655142b0856303360d7414887012a8a15740a4964b0afe5d5c008801b069a3a4421487af093a23fc8708999864a11ea47fc039052203cc0b68e6e8f5f28a4973435d802201dcaa2855d0292592c2bf975700360d34748835c8dd31ba4309861526091ba697f861125f510a6838843b214d0d76214835d007226640b6880b064610ec960892725750d7621d90a88337014c11a407781e603dc8e3401180360c4c0a48759069a066c1e783eb07ca0d8c1ae8011030e04240e381bb135601dc25b87cd136e4d642a98555327a137426488ff0f5e1cbcbbc89a50b3667dc61985df063e1ba247fce8b1d7e3bbc7158ed7011a580a3d7c01100ee12dc00d819b030e1d640a489ab06ba4e542dd4077833600440dd81c70212006c0c3836307d605241a695452c9615fc2b085630aba12c40ae89b72eae384c2a984dd00ee05f43e487af1cbe202c3fa8325052223fc24d97832281) (ReplayFast.packedGroup 6 0xa4c8f18363248136860da855f134e17226bfc4e92f71354e08884a52875293682081df225129067b48a4921c9280e303903c9003413c7e5907503f2292231bc17302ce414a319c41f0431002614a801b000622e450180090c66062c6fe86e88c67006c0049611286e20ec0018295140622e40a4875906e2097c11b86e901f226acb0284b72baa154c2c287352e810026001801b052a280c45c8149069a00240c5863306c61ba4082840b231e427493c902323c649940b680e70d3118ce14a80090316000c00d8a0311721ba431b8105096e1cf431980868013000c00d8295140622e440081c10dd20a5400d800302921d64b028105096e16142aa873d09ba50dc1b8937f231e427493c925f229a408c14284a101ce0022501ce69140528a6303860d24d1280eb208800938f38e46bf49afa132181484a48018292073404d8800927f41e48638613217d228eae395c32035220e71e866d1aa520ee0278e58900305243ac836b2ad21cf41a1858504be50dc2338e9913891fde3fb993524dd1fde30a861124d10a56aa2873d0006052414a870b07d61d5c3e69656821b04348f14757853a0a8c1b8470b829238acab4429580060a54b2b829530ae1c26b2796cb2826472214ac01b1cd20a5234cc13b1076202a328cff703f24362327c0ed01ce3d4a25acf5f1f9a24fc8494295aa8a1cf40a4857f03a60734c71809b052a18cc25a807f08d22712319c149004601acaf09437138912d62b08087137602f412c8470852b05240e9857f010601ec73e4133a13a440c7d08e370116408a086d72d241d006e00d82a72a7a0a542ae810d0656006c00181332f1a595a099ce6902651176385868b0e1104ce14a855d00365e34099429580360a9cd17401b821a1d640a489ab00060d3400d83eb06560a5439a873d0ac2158c2ae8a4d06e258242bf84bb0d121a1c312863304b24ca428787c52482427492f816f0276202c441845d24ca015432784b48a1f37d437684b58d3200ca14ac10d00360cac1f5800302921d64aa28585000e58242878081053616ec25a81c70376194414a963d0eae4f5c33f44b581021d640a480072a8a16ec00d83eb0f9a632400184b5294e58f437444b58f9a12d23bbc60723010c2635e87430611143e0a487590b0a58241b88343000e043400d832b07d6632400186890d0e09d4237850f038e06ec14a86518f9a490484e920f1f42453493689af02de012c07881130a821fa2287c7cd0656543c25ac423061b49048c7843324a904360a484b50976043439e8a4d0d121a1c186964106e10c360a4855d097618cc12c93290eed043625a88a302921d642c29609096a12ec4d5800306d61fdc1b883eb003e1cdc08681890f9a22040e381bb0a1e5e94186454fa4ca42748a6976b22050c3600f8881031200a425d82db0d121a1cbe897610c621bc407d80a5061e5e3c2c4902324ca49dc9368fa12fca5e82086c1490eb21614b04837106d60fac3fb98c9096a12ec001830d00fa020414d82a50ca2043437a86f726d61f14400854f0dd358c48c744ed8c2649b2086c7310e6e0fac0a487590b0a26ac052810d0dd10c36b04814906e21cdc3fb84b509761d644d586890d0e18c43788e89061912d60a495450afe1cf425a9609149a1a2434383710c6254f4514401d863e0c74591400d9f0641e471b90e88007271c001800d054e54f40a4857f0006003425a98210c6204ccb4c83cf054e4cacb0484591406157c00e99f514522cb427685d91d0528a639e989d0eed280eaa289c780060034451c18b2d3d0e8603683a08f5b1eb42aa400d801a000c2ae88a309764ca40a4800d0e7a0dc40018a4d114612ec34482590c661a1c39c8735319200743bb89391376280c0e589c7013d280ebe689c78dda271a3bbc7390e5e1cd43788a4113761a6604f830daf9a072a008c69f0d62141a006c1490eb200342c288a30312000c25d98c9003a67d4330960906e21cc40089329061a1a64116842127fa1c5a34cd4a70f726894ca3869b1c2e11f610385ae861b28a459642bb863e0c74595401182921d64008800d0b0a000cb04837106860d1439883350376228c0c481c7097616c4c64801d33ea198418982db0fee00ac00f82bb007e4ca42c4847d052a143c116815901c61c5c07d86f101560c3425e8a0307de10941e78da10d3236641c899210df717845a8469986261b04ab186fb175a0ac41d5886910ce21acce088ad0d321c3c3bb4da19c7a0c7c98099cb1785143e15d822b01aa2f54287830a88fb0aec00f875709961a24055807d08f90bde18f831d163d0036008801d33ea003459683cf0006228c25d98c902921d642c284592c120dc439889c71b4210849fe87bb0cfe4d4c99586f3266e65d4b1e84ed05ee3a0e41a99ca9b431cc400e99f5165a000c99688010a960bdc52cc835063a2c72400c1491d0a3a0c0ce81ca86eb0c7c53a410d868a052452c88010396007c15d80a11cca0c2c0868bd4801b0dd4c64801d001a1cc4cff8425026d19460a487590b0a1cec75586e90ca2072c7448099332919460508da10ca20c1a755c1490eae02ec33f81cb0de23682006c00302921d64006837086eb000c0a487590b0a0dd40e5819d0fed20063ab880113911fdeb0487f706e13a6603589d694b31d5c094880180de2904341437582921d642c296050022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c84c413bac1a04ec0b890fc827306ec1f58003021a006c0018149069a39a409c435d83d643ea1a2c037008e5e7c3f9880906ba414484a909b211e05a4721410d8f9a3e8201fc0e700120524042806f00fa0204086803f03a21c2c39e8345045a15540ce89c8807f0024073810d007e020403e8085000608b42aa963d03aa13742868e69089f408caf58fa0807f01f4037808502920cac3ab86990e7a0d140dd963d0aaa00fc4e4410d8102039c0048759029204340e8870b0e7a010caa2844f0b091a6614e82a306d5113e39e873103a2020403e806f010a08b40ce89d7089e36521aed60d027605bc87b42c5900a202c3fc87f52eee14e4bcf410d81ce00240dd810d058904e65d5909d022604e440587f504b50a5614a8f5e858b0524aa2873d0eae09fc00d80031cd22eac84e8fa100b649cc93681132e91096e811926d02535e8493b410d801206ec073801b000605241a68e69021a2eac84e926d20463e8493b81131cba5e82086c08100fa002411681d501ce006c0a4834d06560a7415182970eae0b6c1a282c5138204348328fd3217e3d9c072825a821b07541ae810d0226023409c88050ff220744bc81950b7e4122086d14122a6456c8b1810d02510d767de8fc71f163ea47dc854302510b1604080850b76162402d827f1cfe0b1482e90651fa642fc7b390a5211a045c07284a5006e05a459e42c584fe02040428e5722523dcc88790d701e2129416242959ea63e7c7cc8f6b01d63a1212dd7292be614f4bcf412982de1a62086c0e501e23fc2073c009038e006c0738e6b1ce1039e0048101038e052403a80e731720d7405f98e3003e1cf441940e7801201d4adc81010372071c00d800302920d343e68bab213a044c09c88050ff20434aa2857f0e7a55a40c3935924da408c06581d501cd04360c4840b045a0754936902301cf5d3c9324075801204040dc81c70036000c0a48759069a0214037870b0e7a04a42c297f71ce6189412d836b05320a8c3e68bab213a044c09c880b10560432004c01b0292002403a81d303960fac07380a104aa1b5414a47498a42115236ac14903a609fc03e80850036000c1a685552c7a13742908e6924ca3e848c7909d1c4a49e2228c45101da03d47cc44519ef203c48c34295803600240a4807503a60fac07381cb0142095414a8da1000639a4715425580de1d640a489ab06560a743ab87370e7a0d144e489d70b0a385422886d505f9039e004814900ea072c0e980e70e92052412a40e780ea039c0a481d30e93000c734962a81cf01d40a480e703a60a541958e691afd039e03a80090006039c3d7874900fa02142aa963d09ba408c7d0918f220614346be4749801201d407381490396095619582550ead1d064de934e84ab1cdc03e806f010a1554b1e86f704a9193e3278ff701ca3de212ac73d1cc9039e0a4807500120a5400d80030e921d02044c08904aa039a3a0c0850dd224fc1a68eb50e823aca3a4c14900ea1dd2359c53d0a762b1212ac0f101d63d42073cf7f01ca3ff2044c0ed01ea039c7aa4075801202040a487590112026403a82552bee5c042c2425582920024044883b0eae000c74c86e8818748e4219924c80eb0524004808910761d5cb08809900ea07041f5807d00de0a543ac89ab000604bc12a83710532090435186b30d561ad415b88ed0e92030c48dc7cd0a9d1d260ea81490eae0fac3ac89ab00061404b0b8749213a020404287c59cae440a3a4c7c50f6a0852097c9bb0b0a04bc70c40898292000c00480891d561ba4040808512360a52044c00900ea070413f808100fa01bc0428295003605243ac834d06560a7415182970eae0b6c39e83450252161405f97f7270e022431c869b1d563abc0ae9431138216240ea9673127e00e475d816d0276201440587f90e924bb4981922b093a36223a4c0f5124e1d2275dc03900b63aec80291d5239246743fe80eb02de390a757c009010a1d6403e806f02921d5c3988eab052e04a405f809d0656006c14e873d0b0a5fdc31c869b062201d40e083e51d5d2c2e0ef81d71616249c7f84ebfa27a40140f590e89d7744f480291c92e9e4702757c2130f721092755c0091d3339a403a4363a0e2181483a42799c7209e203ac07d00de052438581291389002614a801b0292000c00481d3039601d43d783631b4260e4715d09d069a49b48c7910301ea38ac2854da18142013c1f281252e8e082c2cf8da086c7615cb154075829200240e9801b00063a647558eaf0dd20d34195833301c624fc75a893f05b60d3475d834d02da04ec405803900b63a3c52684a500ea4e2c1499a2306c6184c9004ebb82da04ec40287f916ea184c29d8fc52bde412275ad1c91f0643a48e990050a165654bd04eb380720cac16d868100b60d340b6813b10163acc5268e8f094a4e2c149965d34453ace0b6813b100a1fe472b8b750c2644c2757ceab1d32002414a80032c560cac6bfc2db0292072cb1c834d1afe3abc0ea96369d5f05b409d88050ff22dd430996ca9aff3f4c7b390c71afe42fa755ce9930ae000cb154e99829200243ba4e89a30e463486c8e85894a11ea501c1f921c120063068a02890312047ad880120e1120630684809d0742f430990c49cfb181c93a4e598c0e43fa71bd23f0866494a715c80b02da49b493c8fa122061294024931500ea) (ReplayFast.packedGroup 6 0x5e043b88bdf1b41143e22c80b50aea15bc318830f134a01ec03e8d952c22581428784b300061f34adf8e150e2e1a2432b81c1042615bc2bb84b3335638ac0394519887a3f72039c43d0a3201ca715c1e31cae1acc712c43d213d38563e680032a0e1dc49d781910b5d1f66189843d086a121494346318aea12cc2b78577000618c43ec463782da18da6d0d3890b5d3656b02850f0aea15bc6ca8631020628a2318c459016a12cc3c597f70c621f945154d958006143c6ca81032c0a28a26cac575096615bc2bb87d98fb21f326c4d0db08624372622c78b0f6a0ed439f47e58f661bb437993531c2e16ba24cc499237243848388e9f238d143e3f296050f9a58442ba84b30ade15dc287807d00f60c3c38b86890ee2195c0e08c450ca616ba622c21327ae20fc508c6b321c2395c838450fac22116405a878b017e27140158029004e026c3cf850f0426027c9a986f327124e0a3f2c7cd0aea12cc2b7857700061f6422c80b500fa0c3c4d287e5032224fea8393ae8fcb0c3c3b885ae89331c0424c47d988b202d43c580bf138a4e1cbfb8027013a0fa43cf93af0d6e1eccbb1873e88c303dc23043718942189c1b8849a815f0a44144828f188a47ba045c31f063a14c200cd381003205a449f91952e7e152c8cc80ff0a1a3fe47ee97c68033012400c800f238a5cfc2a580ff0a1a00dc800400f807a1f9c3f984eb2ebe003ca744037811600dc3f387e50fe60c5c057417d82e605f47b590ff21f23f6c01b887f008e1f8a0bec1730092284401e87d90fc61fe40be887f203e077cbbb4d81af8e40826bfcf6b21fe43e4be38fda90673de48c190d9231a462c12f8ff7006e05a425088329afb3e5c416914682b73de48c190d926e6056c8c3449f87720fb224bc49f24ba125c931449f8942127492b403f8a6a127c01f847b1afa3daa59ecc45167935f623d801921f1126622d8499237d354e29a80f11d112e7e76e831f08761cfc3a99281173e189c8f24cb5973e098c311873e988b09fcb7b8284893f127c252925c967b0a2c14991e0942310e492142c7858e1d4a4e4d291220e4a7c250829108f52706834870120ed260629a845b0e023a2244fc613247912164c08187127e03d444f81c113821c0424249c1a1ee476c91f80491aa5260684787012145227e49f8187113e1c0430992a8913f03d487b91db247e4514024828d094a227a49fd17d0e02466a493c439087a491248dc43d21292226883929f252247ac7d1929d229e01240b384a1051a03b4275882c90e331bc0da483b8076189c25088708fcb1f943fc95ee90671f9c04587f32ebd20ae838880da6e611ec87047d1996a1ada3d7c64518890e5ebab9605237243848389195238e45b48bb849d2c1a11ec1a9837b072e20323bac04d009643c23abc04b008e3f6236ac28b0526184c8ff4677904e093a12fc04904bd19c60298297010d19ae29a9373094a1264bab91be8a33184c88544f9a04645340f5910286e353ac3f94295aeee57147ba406180c2128c14a4287a31e408c0ef910283ef07dc81a91af03be446a12fc0471fad096e01c970a84ab4a8421992d083cb41a48ba918d050e3a220cdc2e90a61061e0b7816d02ca436a0bec4391f2901d684a926b24b248e403a90fa82b705a400c413b8cee19c43358de8801b40147c1808b001900fe84a909b1ebe423c01f909081ab014c0434075852639ea01fc1730526128400c401b8fa238ec0f281e11fa900268c7924b08724902001c7590292006c004803f01f601d473395450aba15fc25885612f2e158c39e87351356000c709855309f25d04051898106e269b4cc9854e803701d4004803f01f6013c00d80030292062425b8a11045a15542a98201040a62e429080d704aa246a03ac00301aa01d46c0814900ea592c004803f1112261c09d413981e204e48a4407581aa002401f80fb009e000c0a48759031201d42058087000e1cbc1168201041208142a7813b9cd207b209cc08d00be03c493490fb01ce498203ac07504fe00240c480d5007e03ec00d8003029208b4100820503a239a484e8fa124da49e488180f11d090356004803f01f6006c0a4832b0d020ccc34c83eb04aa035445e410d821a4c0c24e92ec821b129424c92f681cf07bcb484043a03640847428fda807f039c0048149007e56e4021810d13c212c425b857e821b000c086815b029215fc258810900060d342aa855309ba04e4811909d2f3e565409d415b829215fc2588109000615542a98fa1027362e40a4964b0afe22243e48187019605f2086c109031212dc2aa8553045a1374c5c850d03aa0434af587cd2045010e004803f2b72039c00181490272074402195450e7a55a412f86d5069a000caa2855d02b604ec40587f504b6000c0c395450aba056c1a6813b100a202c3fc87f50eae5e7c0cd822d03aa080c162977712f23b94770851924991d5e80e901b0c1e407a0cdc07f069a000c09d880b0fea55142b081490afe5e7c26e819b08e1097e7ce8f990c1e3e6a021c00903120524073813903a2010c12f44a381ca03c480d425f8292000c00d800901ce00fcadc813903a2128c12f909d04b61fcc404960d2205097e01f9641027200fc0a4836b2ad20d0c0cd825e894706247cf8fa100860a54143828d1f1a3e1425187cc82730024073803f2b7204e236ad097212a)) (q (ReplayFast.packedGroup 6 0x1ed43db93370c3a006c3c5857708ce585c0e583c102561f349d786cf2f9a01cc040806d0b721a04528932b0066197c11f9503296614940da830b03aa032e2c38a29101501ce3db861d003615dc0e5878b03a61f3436797cd275e0f3c0c687b52c2e04ac1e0833508ce12cc2b783ef266e1d5431280030b7633ecba28033047e1adc24b86410cfa66ac065988932e6531416d807304be088c2a5862509020c7c1d68f7f232a45b4870907106a609421d6cbad0a7a3a441d68b35169661544334481a2fa41a48b284f722e9097e18980fd0446152c12f8443175a50ac43a40738c82120428c854b00e6395c359891b213d01ce2a580730d6643ea28cc54b142112062a580fd0902395c359910721d643cc27bc3530a8d125e3c586b7096616ecbe6818d27124cc4cfd948d0a4a0c2c0da81d508f216c4242c46b145111e623a8e571eb641c47e58a4920e911d68708a411fad11ae18f831d162e2c9c5958b1b0ebe2a22181c3031602199c57e44618cde19d43348de884df2a2c5548a9d14c62a9c331826e88b7116c943911706f6487a22dc45b220e0ddc879445b86f20df4909436395c22acc56d8a9114d219b413743038cda2c1a17fc02d0369097e5018ffc8147174c2ec8af880d31234033c62128c9006e001839b0036019c0e098070f99019e12f804f0036544405d84dd00ce1e2c00187cd0ea2661436983cf03920fa44188585135603e42ab855d1376143437984c92e7613dc35b85011bba028c181823b0e9216ec99b907b2e2e197c04081632afe075414282ff044e01a400e8ea90f0a186421e831f063a2cfc58c8b2b1c1a2c82034c397092e0d8c72c806908f6224c848908508f2424a1b1d25d24c6426c407914a85ff0a141cb880b26ee0c9423a845b20de20ec833425f8426006c03387cd0ea2661436983e9039216144d5825f0aba13dc0018363010a12ec25b846b14520bfc132848486c707242c2855d135620c405d80bd0f1616ec03689bb06c607242c280bb0aba16ec03689bb09ee26ac12f88310a0228a435a86a90f82108427b82ff00060c2cba8827326a6121212fc55d09ee15840e488310f16000c23085bb04be02049c093530d121bb499b97511b66568c32f4461897612dc23081bc84bf157427b81c9106202ec05e878b0b7601b44dd825f06c7154c379973b33fa586212fc25f0a0211841b1937b2362061c23a44f791721a04740401bac22006a07cc0f901323a4caf2410383ba13da00dc067020601fc04284bb096e12b429587cd117202fc04d8213101a006c0e485190d66200200dc09b04261d443c581cd13561e7c04f86f50f6e006c2a0480d88c220fc0de86b30392143a405d17d21b245d46029068837b06f41df475780921d5a242c43d090a272484f4801924e49f421d92388eeb29a456c8ae115220c7c1c9987a8a8328a427dc31d2c3911d63f4847b0226432a0ded37327022604406410380ce1f343a88103037a07042c2975d1389040e3e687510b06040c033878b042611d4335861f0dda2f7c27d87750a8216242ae99ab039214643598927204a453caec91068cd71a1c33f82a13225150641f847504261f342c1810300ce1e2c3db87750ae206140e485bb0cae19fccd5854088eb1f343a885830206019c335880108ea06140e485bb0e7b1dc40f6447580362f7c3c585850e7a1cbc2ae949708e9200633587cd00ce52f410987510b06040c3c580030f6e1ed43ba857103924c4435085190a5e1acc3ecc92725222e7c91c47758ea226ac2c2855d09f519ae3e680670426160c081878b08c220fc9c0866b0d361bcc98886b3039220aa335c5832e3e1f343a884fb0aba16140e493110d4214bc2a0c6b30a1f461c73c919489f716ec187818514561e7c0e64103820613ea247c6f30a5e14ac268848e89f722e41959891052e1bd404e831089ef078c869439780921dd21bacae315ba2b8454897c115b5040e3da87b702065cfc45c8681312266bc15282970056629c24697450b750bfe07988a280cf000c1cd806684f32f7c37a94cc80cf0e5c2878463017613ec2378575096615bc2bb80030f9a66140e083e90cd6020403685b90d021a2413280670fb228a2033c63709ee13ec22c80b50f161edc3da84ff0e7e08fc160803305b6640c18182ff021e14bcbab8285314e019c71c89c704f203cc01c813510162c2c86889ad21a9019e31b8a2901e60dd40338e830e023892033c1351002201402387f90fd2019c2a0867522bd19ae27d8459016a12cc3c585bb134a18c43db84ff18ea0bc4181866b0a3314644e3466b945219ac21e860d213d19ae72b8072877f270483842fd85fa0caa1cbc50f08c602ec27d80bd08b202d42ba84b30ade15dc3c58003072e16e43b889a50c6216bc67d87b7081613fc13f83bf047e31d401982f10606043c095839b08c2097c41f83631cae43842a081870fd10e5e287846f0aea12cc2b785770b7602040c5868908de000c040826508c60e5a230c46111450e5e0b1806d010202ec27d80bd0f9a1a04cc2938103820fa43358bdf042a4c3cb8a95e51b421ecc37a827b072e570c0f24da197be533413d8d9583ca0c9445141e589320792335d38108b202d43c587b70f6a13fc39f823f05820bfc0198303072e392c08789c10cd6570c3f444758a560864514843d063e10d423a92848c63) (q (ReplayFast.packedGroup 6 0x6e00c80fd03ca1ed43db801b0f16000c0e9801503960ee43e687510f3e1614096975102c65f342ae855f036a075420f80ca83cb0a7419987cd2eba224207ec019000615bc25983970c6203f42dd808104c903f62bb801b0032582400180fd072e2f7c2b78631261e4d5c237828513460794039825f077e056a0f2c07303c90e5e00d85770396074c22c80b50aea15bc00c878b00061ed46229617025a5d8a07ec459016a1e2cbfa829d01fa5d4412e832b2a0e0adc37a96170f6a0c4203bc223060501ce03b807286e710cc21c92ae86e301342454187830e413c0b4906a86c714eccdd43219c8a0b248f542e7ac7a615a052c681014909be0338470837b152c03981bd230e47148e38f7f22da46cc110c4eb06e106f64418bfb235a463417091788033000c1cd8018815f19fc057413b84fe09ec14240dda34e465421591a0815f02bc09d923f015e2cf203bc0f308a101ce22880f701de3dfa01fc13b08c21f9a00cc073007e022400c8077037e1cf472d40778f9a1d4400d803f003202a425b807301122f7c33f878b0006074c00a879f07d2058c2b786310a4a01dc187930f1346154c7f686f305ce5d0406e8e37086a120206ec637031a16c406e80db02b605f621a846a82b7181cc7740dd827606d406e810f06020e5c0ad4163896e1614bae87ac80ef1f3400d81d307d21e7c00a803f003202a425b807301122f7c3c580030ade18c4292830f261e268c2dd85531fda137404081630de60b9c03b974082b7118418182210fd2078c73040778cfe0dcc9c0817d08c201dc0ea80db04f60e5c4058d8902b61f9c23d87f31eb6126c83340778cfe05f40da80dd021e0c041cb807682fb45c48cd918d20ee0d4c28f40778cfe4e04230830300ee36240ad87e903f641b20adc0ef1bda0c847bb8f5b1efa0de41a98b3080ef46040fd90d8803301cc01f808917be19fc00d87cd015205f4281801900ee06140df931103da1a6c35087710b76377403a85031106200203bc751106216143e0855d0abe1bd42c38a2880334dcc03b815b0e0246cc7bf90e101de00620bec0a90aee15bc3188bdf261e05f433f825f086a28a2054c681015105f633f9381075a126407785431efd040e015989881132f7c00d81cb0aee022425b8e5b0ee25e04ba287c1291659142a540898036072c0c28577042a2f7c33f8503015209bc51480890cfe0c0c03a40a986561bd43e08771014b0c3ca0285ba81130d8c08140758c1a397a01fc07300361e2c00187b50f9a1d4403a803f09761a2433f97d300fa0204152829b0c3e5e2c2ae99ab090e4d842a980a5025a02242bb97ef037e140c43881d5041e640c0548a2901c23882054c5030152143c070c31d17f502a630b91871ef217f47fb40898f16006c3da80750ea21edc0e985850f3e1494b2f81d5041e022423c80a90c1a10f418f8e44815328a423c40a58f16006c3da80750f6e000c0e581cf126a15dc0a0879f0a060294054821318de0382054d4c5039d02963c580a50696136c47a40758ea20fa498881d3039e1a742b883c10e7d00fe3e687510f6a0fbc039801b0f1616c4001803f0ae215dc0a097ef16c613cc03a818d037e601c988869d0e7e06f4314973f0a9601f407180ff0a1a21c40ea990304f60a143ab80a908d635fc0b3817d08eb49d492e8d811f3d05f6230817d0fc648dc73a887f247902a61f7846b015106f63da803f0ae21f343a88075037e601c0c68003028213cc00d857707de01cc2d881bd32060cac242832b0a3106f63c587b5007e15c43e6875100ea06fc988869d0e7e000c0a097ef10e101d601f85770ae21f343a887b500e6006c00181cf0f3e01d423a8213037a03fc2a041bd8a0606f428cc07702b61c043e78ea882b74e04228815b22f911d6001801b0f6a1f343a8803f0ae215dc0e7879f028213cc3db878b08ea396c2a08cfb2e8a03fc4e1948d0fa21cfa279d8a713da4d8223ac01b007e15dc3e68503000601cc3da87510ae2073c3cf8075037a09ba1b1c70103ba078c86a426f80ee0c0cc478701227207bc8704077a6e646348da8f8121ce01dc00c41bd9452183421e888880eb1e2c189832b05f24d0c17a8067314e01d425b810b0f5901d62818075037a183408141bd860606f4286852b095a583c2c4860d22be449cb91903e837b0d8c359915f224e40fc2f195d880eb20fc23a830304de466c1bd9178807f1f343a887b50f6e01cc00d878b03a626ac0e5879f025a5f3428c84f30b0a15742af975d036a083cc818541011206f42c3863700ea00fc36a889e8a8312dc3d644f3839614644d5878b2f9a063409683ef0b62000c2b784b32c2e14940da820f320631d4033834b0d6e11c411e84c909e6629c9c4846b050a28a46ca4525ad3a172228cc9ab0f16263419582f10c661adcb2f855f2a22001cbad858489ef2cdc58b8b43166a19e459940a9906645f2050c1b50152028429743bf864610d424c425f877e097a039c07317be125c2b786310f9a4d4c9d7449797be1d54be2863f26a61a6ca9a43bf877e12043808607259d120630392d6877f46b438091a6875b4e041df91871aa63de212fc77724a1094635e840c80e71ed43aa861d00361e2c00180730f9a237c36782510c7e0614b0b81cb047a6722128c755275e1b3cbc5983f0ca65d12039c75500e604aed20863e80e7) (ReplayFast.packedGroup 6 0x5cac88040578e02129403089af1c6a032a007c0190f9a1d4403a818900065e2c9949779014a021424a84b329ee06d4132805d26221a6c35086a31bba062c00780570bf205e40be92c080af02240e180c302fa0f441ee84f10cce2da2007c7cd26221a8c0c59807000602bc71e88830a860d8c5d78057038608d402483d11f5a4b1c94092b7072a003a0c5c41d309505f694f843724d5030e7d592c123e64ad495f924501de088203cd1e124920d3c91f405780ae420423d90ec80bb0214a7b800309661d440da80af04ca12b424a822b03aa08740e381bb07d207142818831320609ec0be80c31c66062c0ce845b041201744cc8078833b31246218c3b187230f433c8bc8831707f407c417d810a01c44fc82092e7505e664a866d192504ae812929f229e07cc18140758032062403a822d0f16394c3e6830f2eba1d442cf812b1c9a59d400a96170b0904ae3e687510f821a949c1407580a200640c4821d0f16000c0ea822b03fe08141038bdf00ea12ec0f287cd2f1622045ea80b70cfe117c3a8866b126a167c0ab99152f0209fcb1e86250c3a4cdc46f86570e7e15dc0e3834b045e030c095815b803a0c7c18e85dd163d04ae9048439249a406c7cc91df05d25072070c2bb24d210e48a485bf191d032e302923c81870d8c5d78bfb01530c7446d40758032081c03a81c502825fc40f640758032081c3e680a90ea2000c00a80750f821cbc3b8952280eb1d441038bdf00a206243c586ab0f661bd4c25966b02ba15742db89a513fe5d8c9d682a880bb4964934926120363e6428b97c68033000c1cd8018807f00cc4dd845680370dcc943842f24f9006600d801902fe1e2c001803f04be01d4ba8805d314e15e42b881410186057203ac17f0976098415086890eaa39bc2ae80ca80bb0064001801b007e097cba898a700b900fe00d80190f16000c5ef803f0af215c42bb80750187167c3e681b5196901d601f814102f20062032d6d700ca030a01fcbdf0036000c01f805c80cb10f421a928680bb1f343a881b5072d00fe00c817f08b215bc2ba80b5007e057c2ce9382807f006c00c805d08de119c01f81cb2c22085a01fc459016a15d42b78051024a067401f80330472269202ec459016a15d4259856f00361e2c001805d0396098c65a87b31429017622c80b50aea15bc00d801902fe000c092819f1cda5d8c4d2403f82fe39b200dc01902fe038400d84bb00ca15e40a0815d0b3a04acbe9401b82b600640bf8065028205742db85710af20384be287b50f16000c3e6807529ba017420f832b0036601c0e785830fb2143a00dc0030032394cc8c80e12f8a01942bc87cd02b61edc3da807529ba107c19580af0f1615c420e8067042207540a0805d2fde05fc0ae85b70b1201443d581c913121e7c03193ad18ea31bc00d82a90d6e021c25e80e3007e05f40c5850d08ea007473181bd2bd65ddc2e987fd25e64b8443e826c83170cac5d98e7d1d52007430c86bb0f0a1c0c465839d1cc6062c0dec607208d062e16182df0a6105f68da8f8123a246fc80184eb0a2e5cf201fcb630656118423c817d044a00fc3fe818b09ba136c28682950c0e407a0c5cd7d107624a48ee417da30646147fb918b0a2e381a03ace53000614d4a6e8211083e107429580750392601c988836317f6220c5d786b9348d01d629a8503110601d430291d082b703845ef815b092e19fa0adc0e1003201940ad85b70b3e5e043e0869b0d52062c5ef87c10dea1e2c2b885790d4a1cfc9d6854b2f8a07b40e480a9037a28a423c807482b7006403281412ee102262288089214e0d4c8f940f9a53e47ec1a990bc80cb03844188015003205fc3c587cd0ea21614b35806481c300640bf85b1000615dc259825f17be1f3405485bb0b3e5e043e081ed0dea0fa40ad87170cfe361c99b817d039603e410b80e106c60eb4b6a8223063e2982070c25b01c20bfc303893b253905f6001818d050a0d8c1d6817d2da90eb60619186850b096c070817d05fd096e51483a282b70fa40bf84b30b76167c3e086f50aea116405a878b2cd65e0472980a917be15bc2bb85b1275e056c0e580f9042e05620fec88308f210e20adc3cf0d521a6c22c80b52cd6000c0c681c100ce11c426e8969114e01f4071815903aa09ec142801b02b607f412d846b063e10c459f425b9c6e46320fec461075a12d412d816d02de45f20adc15b03fa05f471b41fd94b64634218919a82b711e40ad81fc88f33aa418f831d0cda2caa17fc2ff20e10e8e83483a322f911460448351069e41f221cd09524720d4c8ef43bf957637ec6f541fd94b63de48c28ff70a2e07f4af543ad875a0c5c3a9866d16850eb65e7866d17a50bfe8ca835322d9097e22c80b50aea15bc2bb817f0f161edc3da8e6f0e7e59ac2ce943100ba084420e9973039607343e6806718de0d2cb02879f047e14ac35b84ff09b5062e2848501017a154a07ec74b348502268f5909f06aa49f200dc04d0096011c80840198006006400d818b11dd00a601482fe803703f40c2801b0032000c12f8089037e07b43b88e8104c903f607e80190006097c3e683978ea209942c2808501025a3212fc0fd0032006c5ef81e5297a1f320f2c4bb27d506d6a5e84bb0cd5006e0018019003615e42b880fd02c71ed43c58cb501971ed43c5861d0e7e08e43e686cf3069)))) (q (q (ReplayFast.packedGroup 6 0x527c93c413981de04e22a3c47b1c6a443a292c5250f79128e07784a2881b0d7c21c854f0a3e38b427487010dfe355c630840d1aa9150600780b28a4b1efc39895848a3f04348948fbd217e4bb461490408a331af4bdb9a428a1f143c3284485890a193a287c1e33109141e0b68173214913fe0f9904089ef078c86b44f3a8aa56d226dd12924560dec95044cf9b661ada25ace8f23a91266a5f830282670c7c099400ba31e401424c90e9001645ea24dca4d239112668ce90e906f645ea24bc23b04e9122e0b2816f221d121e27d9276890b03cc75b448187da0732034c72d00d111e605e822b039d11d60e4850288d749b491592a1225211ac8204179a4d205e4074903c88d703a40b4800a88c30df41bd928e88bf446c87a8377221d116e18180771d7d115e1c497dc88a757ac7e2445193b2174c50f434b8ba62e9a11fc9ed069608fc18541eba08245840f59128801323fc004417982f249a221ccfa11f8e1c047de43ad850a184c161439780ee44ca1b9c37321390e561da83ec86e7432438090be86e31acc430435fa60249dc380930a83b33afc0ec8ff303be435a1aed5eb20450d1618e82ec86433afc21e9a2285ff4c04a368bfa85bf0a84a8341d983b2075c7f240a381462b4c2ea8ac8859b00742e98a58858b408c7d091032e9a4532161c86124d90aa683c843d214904ce099800d087a3662142d365231d09be1af950684c31b64278412f87760afc15e812e84bf3e4caf5901684b713249ea4257965a175400e423589921b4c2834179a24a4a74913903d02d205e2117c09b017d088626780aa83fb4cdc0de93d483db52242e741bdaea2114a0dac69d0d5a14020d6c43122fd067634e86ad0a1105f60be937c8317132c70c803e830f0f140d68e4082fb253c1b5417986f6002a0b1c2f50661056e0248370825715ac081410fb1de24ec21a928a81bb1504281401b8036037207cc2971a31030e2af856b2a22671a057c9bb015d029633686671ad101e631b818680eb0e24666406989fe20c2030c77d0e1a1dfa02bc2a53071011e4238a9d07ee2ac200cc6db1b3d003e001839b00c21dc42db855d00ae003c03a80190312000c05285790aee05040e181b7021e1edc0b19745045a22f43e6807d021203ec32b980726221a2435086a30a5e02ac023965930ee27c403c80c301f210dc0954047831208b403e86890af21e2c001804700d101e61b1888317f60c7403c40f9a4d603e4181410f80ae1cf403040a580c2015c03a80a481c31d54d1940af8eaa68cc01940a58ee215743e687510cae601c2c281912e89015e00780750032062400181c5045a005403f807d021203ec02b86f300c21574cd587cd0a5e593438b875109a226942c2893f08e1022663685d518c9015e00c8189001e08b407d810900fa01fc45e81c50376071c1e78075043a000c02b87cd0d125d743a883e9285e161431a80af01120294070831f16860e4459840a5814a03e68a4835d203502260c4822d01f6042407188bd011210e2070c0fb0212038c190935481130c7c72283930111032e18f831d162d02be33085b106c638f43a38bad0d660e4c1fa99310efd015e00c8189001e08b407d810901c601f403f81c5002a22f40e383cf00ea1e2c001805700c215743b887cd0ea21e7c1f489a50b0a541c22c93af00861374c8080af01960c7c5308b330ea62cec5a18b31031e25aa065d01b068a3e62057c0f908721be418f87531c8a25fc044c38916ad015e00c8189001e08b4084807d00fe071400a88bd0376071c1e7821d0f1616c400180610aba1dc43e687510f3e0fa44d285852a0e11649d78043320252643e083ef0112015c05780cb0ec6628c4a88752819714ec63c40af8a7630f2044c0af011214ec1c4877517164c3468e40af8e8e0e4c06584410e02624c43b40898a763332030c0190312003caa3405d8a76333a02bc53b189d011e2b8814109e5010e2b7826e801f006411580750312000c3e68751001e15742db87712e8a6454195804317aa35d40238657300e0f240f6867f03225cfc104820327ae16140e1805700ba0c9475489b509ee01841e8831d163501867d59155222225cc95f405da1f649a492291491f32477c25182cd12e5015e71e8363175e60145fd4047803208ac03a800f0ee25d140c480431aea16dc5ea87cd322a0caccb9855d0ea207543c58003038e06ec3cf83e9038a1f9400a85850f82269463a82090d6e01749eb8d8700c20cac023805680bb0cac9c4948d2c9a0174030c0a5064a038418f831d1c8a0e4c58b405d8656015c29e8a5880af26bc0658e5702de3dac7ed90cd058a57f2021c0190f9a003cc8a832b0aba1dc467d85b713fe01d4ba287510f16000c0218657300e4c441e48cb503221a741548585134a08f4d054043801e15743b88cfb003216dc4ff827f0f9a6454195997300ea5d142c48751045607540c4821d0f16000c1e781c703761e7c1f481c5002a16144d2863107de1edc1048c750d6e02242799581021e154c021815b0149010e195804300ba011e29d82f680871c0402b8061135e011c021408984fe0cac9c4948d0a1a59340c893af04ae6144bb18757021e022405280af224e457cb9590bc815f1bf418f87d3164e199c59540a5a1f6395c84a40898656015c02e853d106a2ddc58e8b4b11fa2cd202ed09b2296) (q (ReplayFast.packedGroup 6 0x1ac265877332ed02ae00681bf0daa00c4a1b80ab2b0213dc181823e815712dc00694370af205042bb81490aba06fc0e480e10daa00c42a986f900d656fc2a7845b0272591c3b9865b0e7e196411e83ed13c6132c1dd80aa801b0034326855d0ca5003624381c10daa00c42ae85b90ca619bc25b95810d3e00346fe8521072e09fc8e090e923aa3e0c8c79079093a10a2006c485096a0a1c03b831f00191a7e1818e7e8cdf000c2dc8487038212dc36a85530df256fc3378133050d19be09987c521390e5e0f18396890f038425b86d5006216240e584f52caa13f4286933d090e263c0018480890f5c5c2438257229a463c8819723204518feabf863f0cfd19a6b91904a8c9b19fcabf963d0c7f0a6c9eb44ef8f4203fc94c436daa960db20b1c29702c50e8603783a089bf341c4d444a382ea28c2235c6bf09bd10e60b3881a82a705940a94423a276281a206c6bf09dd0f6e36f98ac81db03b441643ad8e961e6a1b9c6d9264907d692a81f52299077675381dd1d150b268b382c91ef5066e0cd92548117474c89894fb01150b0e1af82858c0e0a12154c6b3058508461fc83f31539082e8f186fd106e490209bd1c12e7a46da018c03100060e6a045cfc524ee022c8244067a67a65ec2a540318062072401881c70daa652436a820b0b6e16e403384ed03aa04dc15482111cae43a421e910e80cf019c36a820b032e085c1b984ed00061c021b9c20b0b6e157436a8031295252d43a885852fee01f4abf83ac841700c40e386d5329200c42db85830daa52a4033965509ba58140cb83730a42036c1054373806216dc2c186d52952019cb02965509ba13d40cb82130b3a67dc105c257231e141c33740318062071410586d505ff5b2c30286072391082e0188067096e082cbe5973f0a9601ac07f82170426167c08e85990b3a270c2bc82c50e7e1b541da864d294e108a162c6a70d6214ca11fce9723a9082e01885772c8e019c07087cd278a13740cb858904161be4290850d01b61a9492f973d24c9082e033803101c215dcb2387cd038a04e49e2819d042e082c00181410b3e018c1da823f0c7d082e0188067038a084a09cc69f0d621422070c6d5295100c610586d50b6e07541ed97cb0062082410283b70c0a19a2018c0670b7216dc36a820b07b608ac01897cb032e07541e780e100a22f942ce80870eea0bfc1628257060e2f54ca38138858b1c3493684e91f4104e613f85bb00b62eac21c8373021a16fc25181131c6a2e0c663891f1b25038603385b90b6e1b5410583db045600c400197cb0aba065c0ea858901c204e428699ab0e2619fc22741398b7216dc17f8139089d038610d81d501c210342868713089e2f5423582c50e030fb420c8256881b16c417f840d091a102c33e844f86e6122c72b9128881b103409ccbd50c0a11aa018c20b00ce1b541ed80030b6e5f2c2ae81d50f121d44a5a83e90b0a11c40c8803104c6010cba287730cfe0d7c5d5843906e604e40898c150c0a558a021c5b70b3e010a1edc20b0daa16dc2dc855d00ce065c0ea84dd0ca6113c6089499278a1df43ab804f0412081404383b707b61c0473f867f0536596c35247578daa52a422780670006140c00880150eae5ba410d859f044308841f64757889e019c36a820b2952157426e800329324f142818575002200540cb81d50b12081c3bf87570d4a0ed4386859b0e7d1dfe20c83ec8efb075403e80e32afe0d7c5d5843906e6023405881130eef1fbc40e85c98b7e0652227c6d52952082c033819703aa1724a5380030eee113c10482050d4a0f6a227d4a90b92000c3bb850d09ba065c0ea845304ae113a3bbd3ab07d914c63b8973b04225d1217fd04924ee3f1417f82db0a611dd6295859d0435082e0e58067837e019c10582010daa083c0ea813707b51d5e1f6834d0d4a1bf2033c1c10376019a3a4c55d0322243a033c1bf0b6e1b543a494b529521d442ae858508e21e24001819f0eae167c0334757826658aa3a4c19f0e7b000c1f647139f8a431c8249131145a2352386d26d1c5e113a37fd25522060de4920420d841a0c3609b830c8dfb440c5c3909c8df303fcbf046d5801e1f2a1dec78f07791a9661985df0039002e8c7900501d2002a33cc093146d0f6e920909d24aa0f6c881466fa29a4274932880f24bd19ae80295eb1f0513b6276918e826712140994669a55649dc21892d889170dcc5d58439091657f427480f11a0504be09783cc88a7114c82443b7a17e4b4495083db225101a600a878f076e0ed4034961730d6197a329c7552ced17f65b6824516b1029605285fc8ca34ed49db87d48c9f0c7418f8b208c9b1bdcaff8741047a0c2a31fc423042d08862319617068e0d241dd8221006518de3fd881f0ffa20240898135032a05bc2df929c80d31934034436dad4209f41a1836c8c6b0f8c1eb8d1089af135c2e64037893a00da319c1092e7d18c635d86c10ea513de27b913d03de43a2312c30326163f1c97297c7209513de0ee84f6890f3e3c2434621ac42536c98f4617839200222fecd731ad9173e14e947513410eb61d6835e8b930424bf0454789764cc223dc1e703c63f920adc15b0e26151c23d811321ad16ee716922489b707ac23540f784ae5b2a075c0eb01ee408a235c4db08d514c618f85308ae343a40fc90048adf26c43a9454fa55a) (ReplayFast.packedGroup 6 0x14ac29793d70b3a166c35086b10a8e0fb424f800d076a02ecb0b849880b7004400580dd00b5036629e80a4811709548e4405b802200a4295859d0116016c0dd821a8117002c001808a802300443e6800b00bb037c00cc02905fd00463e680b30f9a00a4008801903760bfa00cc1d50b72002c00193f50f9a0c4c1e785b101c208740e28019040a08241db80d906c638f40a0875d30ce4c7a00cc00b000600642cf805c8033002c001801900bb022c10d4019801616dc070855d19f626fc14e88810b72041c33881c5038e000c9fa859d040e197400c87cd0b76075418983cf06560fb416d82b930620c44394869b0c7203dc4418e3d0612017207bd041217e45845ba80930c6d022e3bf832a8023000c008819f07d900460ea80030b7215742db80290016038408381c7038a19c44b48503285e15d423197f30022013c102820901161cc409783ec8117196c1d440118b6e002c2dc942f2fe61f3401485890022166c2cf851f0c0a022a008c0290a060044001855d19f60882070c7cd05fd037e0c488bc80bb017463d8d9d1b2e475c5c640d98a7a14ec6ac40c98db6149a045d04925ea4c0428887128053002c25b888f2cc6132401486d301165e0405fc7510f965272045c7890656018e17882fb0d6d00a600584b7111e598c05f96870052018c264810b0116013c29085230192151ca1b85b900060eccba286710b9e1cac39897bd0d460cac1f6824101b20f340d1803281931dcc9eb96f30191022ebc087c90992143400581f701be16e42a394370115037e24486ef0a6502fe00584b7111e00a403180bf01bb036c19540bfb2ae086a05dd13323aa19a48b14029801602ec34080288177003c3e440aba08e57ac7e14029801612dc44796630216058c9eb80630a1a00a4b438547286e2cbc006808b8d3e07242bb862480f31af4bdb88848053002c25b888f294e042c0b193d707de598c29a8313079e075403c821d038a157432980291cfe0efc35e844310f221d445d87db0e0e5cdca3986db1be501e600584b7111e1434b3184dd165e075410981c100f1018e00584b72cc6223c264859d00c61e24369832b05fa4d3a031c00b096e223c085859d0b3e1664b3184c901165a1c19586f7269e0364179806300060fb42e883bd11b9018e39187291c8e018cb1b81ca80f301e4335408b801612dcb31888f09921674cfb832a80f3181c229407793c65d12039c7f912f101a63f8849280cf045c21c405ba87a14aa01bcab70bba2aca018c7371a49002e36a800b0c3e1874018867f277100c600580b508b21b5425b8031038e0674be540319e9a181c752402989761574be586530c99003623d8570801700c4005817f02b200dc005800d00621b54729802900b6071c2cf80032ed207042db80672c2214aa033c0270dd20dc40ee966b0eaa1a2403e80be80b7002c0bf80312872002c0bf8003006e1b5401880732e1e01f4abf94b50eaa05642cf966b0f1e0fb201bc00b02fe00c4a1c86d5001a002c1af80290b3200c42e58bab050a5df401b80a30c0a13fa01bc00b006205fc2cf87890ea267a2014c00b02fe00342db8e530daa00c4cbd94a90052071c04580372bca000c0e081c9017a1204a1786e917aa19fc07b8069060d00de12d863e805305fc2cf8503002215d4cf4400d8016394c0bf859f006201dc2a5973f01fe0b14006864d0eaa67a2006c00b1ca601dc2a5973f01fe038c36a94a70a1a12dc2c1800d00ce00c4b438051000656fc03c81bf024a00dc0f483b9084e00a43a0403780b6028cb1591d31f8a4c2c82492f50a0e0a4401b40778daa002c729817f096e003403380312d0e162426e8003015607040e4960509ea595427e942f09021434326898f026e560403b930b04ae49e2055c00b02fe00c4a1c8079ad0e01cea6e81ca801b52a43a8854b09de5cfa005c6d5006200340058073038e5df40c4970f038a06ec2db855d000601f407195bf015601e438b957f0ee61d5405d84f903d666ac71e831f0282366205dc0bb0146038205dd33d317e0fb435983b5076d02ae018807300065c3cadf807d0b6e06ec0e281892efa071c00686d5296a02ea039c00b001a1b5401880dd015612ec2dc80032ed201cc0e081c901be58440ec40df81be03868988e57218d037e05184ed267a0dc2039c0032ed2198436a803101c206fcca485890b6200c436a976901be01cc099861321d2463c8ce9079051e094a0a0c39306c504ce89491c903c2127c96840df8cc2037c7189609041614f443040e1800616c40e585771c6213dc06fcad115a6094454740dd8016003436a803107d652d404584bb0d1219fcbb4863f05361dcc64b87510d36197c3a484f70551002e00686d50062002c0e3977d03125c3c0e281bb0b6e000c03e95bf285e02eeabf807986be113c24581ea8017003436a8031015612eca5485b900065da406e81c1039202f405d942f00f22f5431f80df03b2136cca48613001503762ae85030aea15dc23783ed039619fc3b983bc81570034045c6d50585003636a8031096e5a1c006854b0b065cfc99e807d2eba03fc001939b01163c3c055864d0e2e52d43aa877301461cfc1ca81f68157022c99e95810a9e02ac0518287064206fc09940aba96a15bc13280772ef5003625b800d039215742bb81410af204e4055864d0da24cdc06e8509309a))) (q (ReplayFast.packedGroup 6 0x3a542728635011100f6392869d0f52184c3268f16802f00045dd86071d45000618880b5007a11647508001002a06143528f4909420b1c26e81b5033a12dc72d8105132616240438e8704fe005c73b804902ce530403340178b1202d477880171e6a0264b9e85171c910b1e18880150d4a187431186470c520d9c0a481c904c60b1a1b3c311002a1a947a4865d06ce393a32ec0b508b2617432e46a58c3a187cd3484bb29aa393a351c6651ba11a7e30f861d014a35ac0d38d7086231ccc188466fa6d2015402980510e5a1ce430e861f19f638047948a0513f627f433297272df1189e0429a108217042c25b89d4872b0e5405a84590c3a187c70d86271e3602946b5445188a217542ec89cc8cd7070c00a44379e323c0421b8ee88cd3071400a465d8c3a695c3a94627816a3ab43138f1a858f02d422c861d1e323ba47a48eb930ba0b1a0f5c4b70aa607ac03583648c7f02d430e863e8c9b56b45b595d68c8f3cec3068ea08c7f3a3474a8e1117623a8a31bc6f7143918be038806b0aa9129e25397e88bfb17f45e2458b8abe548c28f44fbb20218e4238445f89f663621bcc45f06f2162a312c5b316f518561cb8a8b07222a622e8cbe30b662f622e7c5cf0ec61da458945cf955a1d745584461a446118488d45c7924218bc49745ab94ca29e45318a7714e914661778aab161e29dc55e45058a0a14622cdc75d2b621dea2ccc43d0bba01d22c5c37d243115d62ba926c8af317a42ef99e68aeb4994811925f100645322b8c60f0c26465a2a3c5ab032215f2282c2e10a8d0aee15d82ee820f1c8439385a880eb1414083807480ef1dcc03b454f87fa1da4a1688aa8a8f0b9480745438cce19b461140cb81962f42291c4ab0aa5147e2af85808a335bd480c4507987e0e44641436386c655aa282c10718f1133eb5682a10da2133a280c4ab2f9513fe3e6962689fb0e241c98cda85af092436382d689f30ab4239c76b0dca11ca27bc75d07260ce41fb96b9284113d60c6954e89df0fc41c4989e89db13b46a8853d1b0513b629d959e89b7176c21e44b58e8e295a24fd707136d126641a8b7889170c545cb44879646306c5e68c1d12923062240c64f182511f6333839107f2620438893ba887b10f46208391191d100620083fd17b511ee0c685c688e709a41fc83370712217222dc7430e96320a229c7433345113e365931a887b0e4c647838919c90ade15882b516510a965bd8a771695095eb45990e82c7058c15298a684330adc12b4217843239b410b4345856a0fcc1a2442787e2109a21cc6d90cce6354323826708e61aba213c743084d10b64348078884f0cec2139a128853357c53b8cbe884f1db4505858b10b2265a1e6c7472d5d0efe19d83910d850cb619b832c877b0e24c0143bb8ac254ea1dcc66d2af90ede962858f22290c463968310876b0ceccec8b52875351cc3ca86cb0ea50c263338308873314d422e42c38c060b0a1cac0b508b21412108c21107290e5e1c9838915590e5653f83f114f90dc60a28149073101ceafc960d07f201cc402435f87fe0fd41fd8bd686972944b424321a9fe4c9a188c7250e761ce45b2430b94ca0fc45314083810601ec2a94303811a024c7ac42ffb2ce3c0c8d4843d249d090608997ad319d06b6120919f035a464217ec0e50cf2560cba542fb86f2267a021c04314950bd62a284f085e30bc482142f3a60e44c42c892f485e340f430a9000858749bc305918a8573672c1a58eb085531cbc2be42918fee56ec8c3860f2311024603f945c811f024404788c0850f16cc4a84285850a182c30191aa850b4b4c30391a884df1adc04f9a1684af09cc18542518e8a1de211fc23f04a101663c3805884ab0fd465e4253ab9251da128c2510c16183497c4251a39618248e24241848210b4215917c848361b421b9180847f180c30386052385088630a92a284370ff4658420b87c22d820f5c0ff1add07a623e87c083bb339c1228d3683470bbc6a6824519fd043e49d810f2331056e05a84eb09ca388a0a0c3f5121104fe3ae83f7067266f498f41378f9a4f42099c1051c8d04be89091330c8a43d2092c5d51ac904361fa891d10ea68c2083c391072630f2006c5ed001903de02780550a55038697a9679245d0376c8a832a81b303642f085eb1b19036657a85dd15bd02ee6988c1b2726338a03cc3f333c1017643b844080870cec19c8c40801b177c57a400b801a1a7400586d5192d002e00686ad0d3a002c05a84590a02187402187cd32f2529c4418f408087187430f87c91e820364cbc400b80160034c4b83cf0086003c1e7800b001a625c3e5804280b75cf474d4043896e223cb31933d114214d405a84590c3a187c3928313294e527409f86db1e9e3cbc1df851900f21d0c2ea8dce80570a741374029b3861e8200cc6bb2d6d0036005832b0056003406d80df00310036006800b06561b54a5a802b29520fac9fb86810052002c17c85b72fe60bfc45e81c5040a07541db88831cfd00ae01581c500331b5400c402b8016003436a94a90b6e52d43a8855d0b0a11c401598912fe60cac0c883eb27ee0b6c34083e90f1200a408682ff020e22f40dd95b90ce2075402180f704fe150c0ad4011af3e57cc4bc400d80220034bc087c90016016c02e400d8016016c06f80110a1a00a42c480030f9a0cac37b82f905ea) (q (ReplayFast.packedGroup 6 0x1834359c60b25350c5e156831707b51ac637793d706224f3c24b46af80060bba26bc1ab09ad1ab637a87ba8d47165c2c6912a8c4b045c1be814e8adf0c7c2b745efa02a0dec7f245d78b660bba2e5c14d0c4514a6255991889e7549c5f8444f8f02113a216c05128fd05861ca8160876b15743a884e4861314cc4ac852880f30fcc279807885870f74c0e947109c102262358088856b219ca2d428b87aa0ad42eb870f0e2225342164219adc2107439883e9309105ce23794f0825b1b6418440cf863e0c7458e817316fe04b4c8a83e70626033c5ad856727562dcc2f78b6e819f0c7c18e8b1d02e62dfc096841f0dea0c4c5a583f10432660c5ef80cf1c11086618f817316fe0c7458e812d322a15041f3841f16de152c29d8625259904b618f8a6704460c7c10c812d16e61594145818d0b950a2e18f817316fe08640968b730aca0a2c5ad87711696250409e8b35134e5ec2096c31f0516299c5ad818f04462d2c09e86ac814304b4050428b863e05cc5bf8219063a603458e421987ce0c7c53382190be62dca10cc31f14ce2d2c1f3817316fe15041458b5b16f60cec0a6842704322df442f87510a3e23ac0a4932116690a2e18f831d163a05cc5bf81ab27c905ce18f828b16b6000c59a817314ce2d2c19c83d107ee1b6c1c4892d152a153c4399a1a82e70c7c1458b5b07ee000c59a83d10db60c7458e831316961da41c493a3076a0aac1338c0b02e50a2e18f87ab05162d2c1618903115a1a8a356c00316691a8e5bd80ed054b24c43a9428b863e2df40018b352c4223c498b82c282e7179418f8b6f0a760c7c18e8b1d07ce64545bf854b0f962d2c15283fd08324b42076c3e90f45022636d86c107a60ac4044831f2a560b4c21f870708860a2c252817301d91a761fd832c8d171d0c3ae99548a4f0e241ef874b0a4e10fc34596c910e910a61e9866e87ff0fac3ac995887cf1a8c1f38d610852358c34e83ff158d1a766318223197e0fecb118d5c88531a742148d088d3b0f9c6b08c6316e24cd447b88f110b64c5c2f68ac7197e0e1420985e904ce2ff43478d508b27164cc5043ff8d3a357a1f3cc631abe1ab46b183ff17fa0f9c34e8ac687cf0f9c684814116e10f9e1f498e508360f9c56346ad8f561ab49f68d088d5b357c352c15b088b182c04b43ff9aba0c746af869d158e0ffc65f839108fa1114c858d5b18c60cb443b4445888a342435283be888b11f46ad86ed0ede0e441fc831d0d5a111443c88c516e11ab611198fb158d1a7e1ea82b528121544439886b11f60fccd098ce90722682234ec69f0d3a34246b098fb033e318c5b8839312f623ec3ef8d6127ca32fcc9c8bfc8d3f1aac34f8d088d571074353d84b07d268da34fcd5d197e628c5b8469d9ac232fc3a1885716e10f9e34f869d0d4a34245b883e107ce3582352c3d316e11a8e0018d5c8d3b1a8c0ea8d5f0446467cce8869c8d3f1a7c351c3fb197d1a7e631869f07ba2dc234fcd5f18c60e4c1cd927a8d3b49ec1c88cbe8cdf088cc5043e38cca255a193c74b266a0f8cad042e385c60c9c4bc466b8d961e52061c7512fde030a334c2451899197636e93ca8c8f07a4555463f8d361b3c3cf96dd31c5150e2a181a7185619b46164543984e150c612463582d60444afd44158eb25702207d8c514cd06760ce840f082a2afa10dc3f7043518ce20183fd154918a636586c916e50bb615586ab0d6a4f7c17643658912544ca12852b0d4201ec1b2447b87ca11ea311c7632b1111ee3ac8341086e272c2ab847a803b0074c6b42a5854a2d6a30fc55d320d187669f824519e116d63a193d8800300046bd44cf8002133a2b9c00118ad09be000826e80c700040314133800204ca018c0010061141e000966c89fb00044e744f7800228aa277c001144d139e000898e89cb00044d244a180024e0a228c0010ae510de0008974813f000404f412d800204b2204c00127290e56000966a86cf0004b0c4365800223b2090c00102410c4600086b6858f000439f42c396f260cc5a542b9883230d2131c26305dd07760ee8de484c737846718a771a61096e6de94d084330fec4cb41fd9c1e13c20f5c6d93311079ec4581e703c63f8a0f4c39105dd06d65848b12833b2afc2048aac82c713f4283415b87a213da09fc07d02c504f61e884ee816b16c416140998ee207a204bc3d1027d005636f801481130f4c38c405b8de2086201ec25b03f900561f9939880031c9434e86ad016a1164000805b002a00f40e281b703861ea49ff850908a1016e000869d0e4a022402d86690f5102260008311016a116434e8109096e19ac3d6405b8b6a2eec01e8001016a116430e8623036a00540a481c50386283c0ad8eb104c6022431a8394807b0c4401e8f49000202d422c86ad0d3a00540e185091c4e18cc34f84e71e7500f6000861d0c3e69a425d94d5002a071421b40018cde000200bc5891c01000605a845900021c6c09e89b88003187431180170cc200540a48099033a0004131863e800302d40008099033a38442758311002a00f472d858903d60d94286809700b5067630380008133000400b8015029216d434e872503921ea450782b90132022431a86071d29026630e861f0bb2174c6f186a31bb100f60008017007a056c34f403d800200540a485b5016a1a7439281c90f52283c15c803d1d3a) (ReplayFast.packedGroup 6 0x643c30d88c90bba32744228c7927ae099c00a4035aa36329cd0180351532059464785df0bba176c6548c7919061bcc264991505de31245e9833b063a1b7c03c862b0182647c64e403582ca323c17783f502d600d4439866f168505aea8d9a03194d05960b28169953252cc2f58c7882cb059465387c70ace64f462d8c6b07aa1764624958d11e21544a2d8b4282cb0bbc0b29653153105964ca89f518b617e411183f50ea21ea41e78b43314221d4432945b1891041e2d381070aba66d4a78415590d2219c45b88ad2db5054e46f8d3082531dc42ae87510052003c2d494dd2a7d048e14782930e0904463a383dd2a3104065468abf09e2299455c8393340d039ea9f94dd01cd03ae0e681d1020208b2073c55d0a8d0396c5793d72b020d0ca7640d5aa6656ac3b88394819b1f349f440898db60fdc04493c280e7171446c40698e420aa200bc017074240aa033cb2d0009005e02980511fca17bc00b806700d201cc7e940698292019c02980510bde260a033c02300de0d34033825d2019019e00b80511fca05a41a9834f1fa640c40e281c9037e40147ac8ff303b2412418180672bda204c2e98068802f01447f280552072164400b904480e7192c0a94005ac52463c066800500e6440c0f7914c80e758a48c780cd220600140fc90230dd2427408881fb24aa261c9208971060a483c1bd8169026a201440885e702a50016002909d01aa49ccb14918f019a18d2002d629231e00140c0963300e5035693b9629231e062400296850c0a49b2039d68524d9012eb3495c48013176c0b14005ac56001400492730312012c8118dfd2c69012e0049273019a440c002804b0b2e499402a84ad13fd012e060804b001249cc0ea8073096e12cc256857480e700144ff804b019a440c8a68117000a075402a92650a2e01cc40b88d5033642741b8924080e71ffc44697772e9e09b40728fa080971be41009023009649b428980eb04064954004927303120334881800503aa0594088847724ca0154256840b2e863e84bbb87fd1012205417d92412f1256fa025c20324aa0804811800924e606240669103000a042425b80d5010e483c18382e912c90026025914d036e08a4004404b819a440c2c7816b03aa045c0208813100e04a47d0808d2bda16fc93b4009840649541009023019a440c2c785b1000a4274088860924da04240f8808701aa10b4907830705d225b2002c04b229a00140398fa1037207041c3800880e7039c039910281cf012c0ca914c80e7012c8a681d52c56080410181b720464954039909c8097039c03e808503aa012c26e81232c52463c066910302aa070c7d085770a06154c08f850d06b9055604080851cae4272091d2730246440c066962482470014939804b09ba0e1c091918f02aa1fc440384931f424b5430b909c82ab001402584dd0246463c40984a28247045c0bb81d50246204c2c7815082471fc4403881f02523e84bcf90230412048a094c1c325aa4272025d62b000a075406681f52206012c811820924aa0bec4098807103e048c7d081c70386492c4be909c824707d40c6812924ed012e00281d50126048c7d080cd220649dc03e8085149216fc936804b05f9048e066910302d207540e381c324ee492c84e83510b7e0902073c1d524ca05548a69629231e00140669103022e066c0738fa124ee204c40f85bf030e082492a81c702460e9c92540e7800a4994b14918f02aa4534066910302d249dc04680e683370334881816903aa165c0a84155800a0e1c9328195220605a4b15910303aa06e410082031f42408c37f85170b2e05520cac005070e03341064187a046024c002910302d2039a094d14d011a04a2072d26d2c0a497a025c50d0a990016920962b00fa021404089b7241e0a7c0ea8005040206e410181bb20463e84421819a800b07d4066910300fa021404089b7241e07548a68005038a071c84e8fa124ee059404680e50b7e408c0ca82091042495440a8624800b45340669103053e478c03e8085010226dc90781d52496001484e835531a2142c1be880524ee495440e8209204616fc33c4005a49645340fa829f23c600ec03e8085010226dc9078231009601bc0ea81c31f42210c04693a1029219341d2800531fa208c22487f5030e2914104902283eb0334881811702221be48a641f1a13a125425b84b1095649cc92f926502e2112c28b858d111504a68a681f50b9103360bd80cd040e1b0c0bd8df9019a081c5f2968524da408c0808fa103e21fcc09441f18802427406682072f4e56f4920816f2f9d03366fc9023080242740bd925503e207540ff914d0226024c11580e524960e9c0c98821104620243ff897d2482033428685130a2e49b42919264819b024cae280cd00be0ba4c67920f069a56720f8cdf9204649540bd9439045a5a148a6810124da3e840f88a4924ed03968a680930226075411581c71f4249dc0728a490b7e49b40ca8821104620243ff87f525aa0a54bcf92730a1a13746b744019c9a49542009241038a10ac9254401a9ba04746cd9255036e453410290230dfa651c0ea81c3038a65cc93b8fa1249616fc07283a70246208c3ff972905b6100461046fd823a05ec0ae46f9836e4272374c1ef036e453236ac4e92bce02c22d0c5bf011a168231ad1030b1e18d2361d43922991aee2c791088d6f))))) (q (q (q (ReplayFast.packedGroup 6 0xd609285411a86009c00486f30a1a1e2c35086b509aa586c01a813314a21474055973b042e1c84397822b1c2615f2055c32b0b0e0e6c0ea80a5016a081cbe5808504f6180c87f923d06f6482a052c39b24de48ec80e8f9b087a174caf54035824a586c1cd85411a860cac01381d50de614343c58035047e08ac104820709ee123c2958085095e12a471f827b014a05e4166860324cd029629e80a50156033c3079270806b04942a0973b0e421ea401a964a813f4c3c1844027824a009c2a087712952601cb2587b5006b39440e28202804f002401386f3024a1b4c3c584c906220aac208973b325e0fbc04f80353146035c1ee98b91795035ec518391063e10fc43c8877108222b4169893104864cdc5f7409fae760fbc092992f0de61044013878b00121b4c2648311055662e401a8b1b162e2ef443381f1115a0a9201ada0308fa0c7436f839105560efc21f84f110f2212445d82ed05d614d4133955508b9009e09280090de6035c208992f0576009c5b48b2b08ae029a013c6c1024a035cc9782bb2e760fbc3798411004e1b4c3c584c906220aac00498b9002a0f741c48035013e10fc1ed887881af009c092876f176e0c7c01a80a7b172005201ac00907120864278802f87e25a9a013c125099200243208219317200540138b6907120f442028b2b325e64546e087210a820eea013c6f3024a009cc5c80150736086432086d30f16132418882ab00120c7c1c484732d7e00d43d4809f0ee21ed405380db1b824d3c017930f104a070428440a786562fd41f89234813f00241c4973b325e0fbcb538bf4806b1c843a7992f184d009e3dc8721293900260048027024a6454c97876f0eb6107c3798d430432027c65c8cb116921e1401a409f804e350c0049915325e1dbc3ad841f0de6027c1068ce4813f1e1c6a18035169e176c5a840359a861b040d98cd70bb63382013c009322a336401385db19c5009e0048d41325d0026092803500122f841778c47072608640134009806a00240928219013e2f8c6618c49031232e204fc09f0a82350c01a839b00120cac05385b30152136c91d40a98bb60072053cbd9197e30fc0c48cae813f0494059803500121bcc3c597810ee264fc3a8800f0aba15f42d485a5040e064411f86cf0a36000201ac00331f632dc09283eb001233045f094b319c60cac5aa831507a6550a016c20f039d002609294a9300e00b40048be105de311c01a8393004f09b465b4009805a0494a5498072966009c04f86f30f16150401a81f1014e00245ed8cb1300a3102053ccf518922d5cb5f8cec801300242e885b3063a32bc5a78cd5187e058c4c5400986560e6c004867f247615bc952402db1720492013c09f0de60494369878b09920c444c284dd0a1a2f7c3b78df5083a00b409f82c1004e035c053809d308a142429a846f317211640ea839b18de055422881cb034e08741778cb901522f8a016c12517be10743b7809f0de61b4c3c584c9062200b411d82370656196c32f84af0cc20754c03933730421a24c5b966102ba62e411a81c1038e084c290823e846b1b4c26484dd0a1a08d42848535023e11640aa81a705de32e45f18631348d069e1c9825f034e32dc5f0826db24e2d520d3c64f1d521d841434155979231246238db91885027e37981250da61e2c264831117fe04940fa86f3327e1dc436984c90f16055404f855d0ea20ecc0fd800082ab04940fa978107de1bccc9f87710da61e2c26483110556601c2ae83b50ea21424237826d001632dc1778cf319d665443a281a702aa1b945f0426d89fa4f4c1b08c6e84af13ccb9c4241923a238c990420d8bb6336a0cdd9ef0f2d049627f8201033604946a58cfd18620bbc3e683912a1e37dc5968684824b594c092819b040234c4d0e85db1a4d0496100819b0de61e2c1ea824104ae606c9c9886b11f6594c09284c9041a565c177420d8baa08346e6412584da1764092426d87aa4e4c43588fb2b1a231c5bc42578402095ca598ce284af08043e694a70bb63362120c2012966306c37985db182608563e693c4841b1b44237933704de1422101c1bf042907c6264800303e104fe09f833084031f3405941ff800632620fdc75913ae0b1a0fac04f00aa03dc7f6862e83e350dc267933683b30db490341d189e2349c65b8bf31a761b9413485b30c9107260d881b98bb634c20d9c439116a233406d81b330fa0aaccc341b38c361b643338439116622d41ce88cd097a4e7a0cdc41d34950656b30964083131afc29e82572e71061e35f8bf12d6a62f20b5c42525a105a63a18015802a059465385f9192d05960b28c8f02d20594b298c8e82cb177c65481b318b600540b28a990bb6320ca53991518f20bbc5e986bd051505962ef8ca9002a17dc2f98c79294e320a060c31d00f30cac00240158f9601e400a8c5b02ca323c0608a9907920cba060c1650bc2323a03cc01518b600d61f487cc802b05946478015272e00d41f88c48806b546c653801502ca323cc0383cf00f232a45a182ef02d632743b780c10dbe1b745e9803518f1030618f86c10562181438388cb10ca1a54060416b863e1b04158861b0db2030443a88cb0b2503063c28865073a170c1d7407982ca177c6474015802a0bba01ad92f27c100563e5803518d614f435f8165191e13042f085db1532320cc8a8bd31c3e) (ReplayFast.packedGroup 6 0x8c5548bdf07de106c54e824100062a2a012c5d90baa2a7ca888aa480471d0c35e879311ee22b447c88bb116e186c36c8667116234bc3af987d319a008c091870302ee12f4bf688c1105e0b74119826a80471b6433381eb2da61c0a00fc3fd0a4e0e2419b876907be1d2c3708765277a652c2a7890310a2216caed835b28ae0a24118824c802f005c011862f003e1eac05f4023803e1eac00b806b00aa013c03780710aaa154c3e484c930ae00149a7893912aa0c544bb401f80461f2c00f4023802e01ac03881f50aa5008690e837b2505007e00f8df50f16005c035806f00e2008401286f3294e1554a548a43149e28242a081f1004628d2012c01700d601c42a940238d06198c083402180aa014401087712e890086010801700d601c42a98df513fa0154027806f00e23fbc4fb868701b617549854021802e01b42c480232ece0082011c589002e01b4bb3805500a2008c890858d2259008e2cb80550c064bc2010c05500a20bca00fc025144602dc52e85d501c228340298021003e008c028806f00e201dc34340e1804a176c511405380aa014cbf580e1148d02de0128a23016e008c03799f5296a257c12e899d1472092490040b78ba652a44ee4025a966005c03580710a9a64f499f81ab00da01bc03580711266013c028822d084a07da00bc0b701ca005c027806b00aa014c0378333000a24e418f86370b76251200bc0f7149e015402780ff01ee293c010801f004600946178017023e285c3a8949d13a614dc2e99300823f0684a5c40f794a6008400f8023004a03dc61780170bea285ca80993d13a5005e036806b002e24aa072c0b701ca02cc07b89e8820f0154029805125ee599c2c8812e81ff14b464b40e5816e013c02a85ba802f08b4027805529de005c028849b03be144489040db9402199c50240b781b6013c02a852b00da01ac028806f00e203944f989e91bea02dc4f289ef0cce003c2d389df0b661a8c97740e58f9601b4035806f00e202dc2f185dd01fe041c0728a052276286a083ca012276285a072c53b0cce039207fcdf513fa44ec50940e580aa013c9758517207d036e3d587ca81af1b74ce740d1a73a157cbf7800f264d02aea0784d32a22157c08394dd2c9654fc2bf85a5013f1d540c8407dab0212ec9eb829b0ee61bbcc6d855d335605fc043807d0a560344069896080fb1574cd5817f2b021dcc37798db09764f5c14d80870a9237f4abf9673058a1d5426884d5058e0e540fd8033068e62ba01ac7350e4e56049eb86ef316e294426486d10a660c4418086b080630cac6198004800301f400081250da61d44a5986f3004e00d41e782ef0992137400498b90062027c5cb8d2733620fc4a2d946710ce61546da409f85de176c6988ba3191a516ca9393208063645401883b480fb086409240358002601c0924001804e00d4000807d013e2f7c20e80cf07a62e5c6a180aa819f0724693409f806a049400083cf004e0bbc03e8d430432027c1e98b970157176c5d1409f8cae074201ac07d325e1dbc01a9407013d000601380ab00fa00045ef841d1a4e350c0dc4001865602ac0928001004e002410c84f117e62d9c156826908e631641f581d8815700241f88001004e0bbc15b8391314901f6000802700121bcc3c59781322a1dc4c9f83ef05de0e4405582b700fa6292055c12510f6009cbc083ef0de664fcc8a800100121e2c5f98d3116ce343c156878509821b343a883b50aba22fc07284f080fb0e44b5483d116522d04342807d176902963a185b3014902a61c088f6814b64dca56407d8eb210242ae80e48003009c00094a72c4e00b4a5980a880030c4c0008035883e036c13c86273305000600094b3004e00742ed802d8916304a000c1250ea252cc0fa802700121bcc3c599150ee264fc2ae83b50932007407285d300021694ba285310b6e055c2958533137a155411c987f0e2e07a49d78035255100060138125322a1264a59801d0ba61e2c1da86f3327e1d442ae80e50ee20c4c00481d508fe00b4280851b023e160c2aa807d30fe1c5c13d813b000100d61778543062a64a2000c313090a1d4400081e91f4a4854813927f05960b8a000c79f07d60002016c125076a1bccbc0858903ea009c00481d5005a0824103944b0a5e276c1cd81e92622442c0e28e55214100b60929781004e002401a879f289658440164035ac360e6c0f491990c1a4a72013c6f30f1604940138035294e5e04c8a8771327e1d442ae83b5001e000c2d285a90afa31d40c886cf0622081c28d823e8123003c05a40358de6024405285a32896049401a8bdf083e0cac2a080272c36161c05586090c0649a2052c091006a2f7c2a08209047d024601a8027019e03fc3c58125004e00d406780a5012204243b78a510e9e141c1098bdf083e0cac2a080b50c9e068405440b5816a49bc3039188814b049401380352a1e033c082810900fa2f7c20f876f0a821bcc3c5865b32325a8424b82750a36195411e879f082a0cac0ea850d1a86161c05a80a4819f15543f08528806b009c3798035083e036c04f9407180d027e06d841f3306617c24740358a82009c3798035013e035c29780cf047d035e6a185871a860cac2a0802701ae000c05540d78de6009c2a08035013e0cac05a85010a66033e10480692e7502ae1cd926f247610f42e985db07cd)) (q (ReplayFast.packedGroup 6 0x4e01c9031012609fc02680c700961ff400987e702de4a0c15382a305324b2c2828839243906269618605259105fe28685171a924af20bcc17b25921814bb392c28093045c02481d701ea382a0bbc431000901c614f8070823b01bcc764071a3ea0a6490e82a7259602140388005007609fc04081b70386455c7d7884301de3af43f988292fce4ae408e91150aee129c962411d823a366c95982e102b228f4102903082cb12e42a4806a82c31b443aa846f2dde50dc9ad93f280ef0a7403b4125852e01da025c5170095034e37b8310819f1b64b5b40ab811a03c436a40a58e8e0fdc1c989368143035c4648785098a1972018c7c90061018676f87e2804b009481d86131ffd010e1f486a7083a677a01bc12502ca033c29e80371a52179c2ed85e3157e34cc6a18d1c806f0594067854109ba010c0bb8037014a29440af834b0a962ad465783910446079c8cb80d31b7a1552021c165019e150435f841f32062f7c3ad84f10db2199c38188cd119622d4456889508722e4c1c880610b66180c68997bb08b201a201bc1650086033c2a086bf02ee00dc3b787b509e24b3436c866725f61c0c12d88cd253622d4c6a8377195e179c54e40378dea05940bb878b015600dc3a881610142448c8ae81ef156a176c55b41778b662ad42f085eb1a4252cc6894165b22a05e499e81650bc205da0bcd915015600de01b85e10bd634520bbc129157905960948d30824b1f3402140178aca65f400b40a58156176c2f38ab68087589c0b280a5024a010c0bb8cbb07221624bd3972f0b6654f49534177958232ec0a681018b1216cc11191cf2a9a43a2021c0ab02ca0494cff87212a1e13c4a5a99f50f4a0f3c02185f30201010e5b08d2d18a610f402183e282cb02ac0bb40a58f2202ac0928165014a05de69981658bb60492052cd35014a32c2092d4b1195e34a40928d2b015667d4690839b0ba60e449554125824a52c46944125a96232bcaa8839111f61f7cb138ab52b9a6412072c74b0e861abc0b240ab8156039406881b081cb52ccb298ac10bd6347a055d653296602ac55f85eb1a3902ae3c894b30abe594caa888fb0fbe04940558d1315661dc4bd88cad01ca193403a99048157594ca59812502ee16c405585eb156905deaa888f7115a1d0c2f59567153904962f185e71565013e0929653009d05d63a196cf2a19013e53f804f0bce2faa092c04f17d6176c5f6404f97e6000c0928bf702ea2fe458d8bf3063e2fd40aa832b179625245f786cf009e16c49ed9311038a0242027c12517ee05d45fc8b1b17e62f2c5fa894917de0f741c98747063e1b043b8983d09e21bb42ad866100c223a447588bb0fbe67b421f98cb17d100d6376878b0ee612240278961284a00d41b2412597e61af45fa87430f2215740bb8bed0baa1e4c47c88f7116e22b42ef8bf90bba2fa4092817912c209820bcc771024a25840fe417782ee2fd45f987910bb214f41b984f114762fa42f49a2517f105d60ba85df17d905dea888be682eb15942f48be90bda343453f4155863e01e2079c5df19bd02de35b91970c124652051c3c31bc2176c6e240518e860142029c7450eba0fdc1e883390726056c04b946709c65ae4029817510e62384123843f17e203cc3398aea80fb0fd4214405587be6834990405386720fdc1e8994f12b901461c88a0b07aa21d4c82404f891201f200fc01f07161d1c207838b0d921764aa888f710b622b425a85b300a9007e028804f11c660049908661003e2b1a027c7db266a299a00fc051009e028c540801f335209cc05b401f80a22a04566801f15aa1bd410a404f80a20f7c540805311ee22b4c0093210cc22b1c0278acd0cce2b3a027c38b3352099c0274017802e07ea09fc01709ad04ee00b847a8217005c0854133802e227201fc017007d02be00b80ae825f005c0c54123802e101a08fc01709dd041e00b863a81ff005c44040f7802e1baa072c017134d038600b89fe81b7005c4f540b7802e15b2043c01713a101de00b89be80e3005c467406f802e132a036c017137500ce00b803280d7005c0434051aaa223dc45684b50b6623c42ec834d07360cdc3b1838b0e8e01440368ae900d6155c77f406daaa223dc45684b50b66176419b838b132229aa028d55111ee22b4c0086610bb20cdc1c5855d00da0144ac0806f1322534c538406faaa223dc45698010cc256041ef86c90e8e2bf4037877128d62c0a037d55111ee22b4c0086612b022bf41ef84b50b620e2c478931710b61764027864311562c0cbc085a907de052c31140518bb20cdc1c586c900da0f7c1d6955111ee21443a383590b8e22b4c0088f911321e041a6806f06ea12fc9a697bb145e249457e861b2aee1b8cc608051022a1134167808f04660a043eb406faaa223dc45698010cc20e2c2ec805104ce66a45439813150901b62ae806b8eaa554447b88ad096a16c42ec86c9066e0e2c1ef83ad0262160202ac33707be0fe41d68e550c45014e1ef959680a30f7c027c747066e16243b1879711ee214442d835b1caa0e0a012c6110c1e3ff2011c023155e00940948aa2804b52cc2ed8aa48047245448c86f30f022ab40278aa30ee200940118aa9091201f4aa0404f804a2ab43a186bd0f02245448c86f30f2623e4011804f155229f45ef876f07de0c5c531404f955a1e0448a89190de6) (q (ReplayFast.packedGroup 6 0x172029c04902b60292024c2230092014c052d3ed14c9014e22280528093014c024822307260294cef83e9015e177c55b40af80a623941c98049014a088ccef83e9009e1d443ae89350abe06a40d281bf0b0216142d88459263e23a4a23932f0bd22ae455986cf0ae602ba052c3f72d4d014e11180528093088c024805380a6237c04bcac3048a2ac2029ca7916061d349f68ac2809310d411183930e8e0d342ef860b0bca025c2cd86db00a600d4cc7804880a703b455e404980922ad201ac05303be4fbc021843d006a2bcc57d8aa5066e0fa453693c705862a0a01ac2230bd6179c21e839b02fe0f7405297a707d209948f282491b9e374c66f8d8b1b561d1c9e38c19006a3734a718dca82ff2ea45c88753174a2d44c068ba302fe2c8a052c3dd07d24642029c053014a06741eb8339087a3394270970328b5067602980a528ce25241f88ce2814b014c1d28dcf033a0e4cc938c19014a5a8c1258867115a4c846d59915088a374a052c3f10045014e3a98ba5036a2ea44a5894700a619b405241b5874a2e8cc0281b5090e29b4c8a800117220dbc5c1419d95e6067464441df9a66314c6968d3112922d820ecc32b003a00120ebca61062a29ea067c667019d074612782d0838f1d4428f933f037e601a0dac19d174a0e4c1e883f50446056c2208ba910ee22b4a698ba10d3a2d420cecd2d1b9e05043a940d580c61d0c35e879101aa2bec558819d0f2623e40e381b515861f0ca598ad50a7a2b942a586dd1e7e663453c41b580c61d0c35e879311ee22b43c897ff2ace06d400f85b315361c7457841c780c6071c558419d9562018c0ce81c7848a59ec561419d8bb22b5206ac6db0b9e018c3a186bd33a60354023994b14c9035603186db0e860354319994b14d90356a8e83cf0d160fbc091406380362c440318b1301aa1af407281d10f2503562ea85d915ee544456840638402006e53a831f0006005400d8abf155a1854017401b81aa29d4001801507ba0c7c0318ad10a7a0fa4cc78af70ba6491c1958681280e4fd420d88bd0035035653a8003002a0f740318ad116261f2c23581c70025018e53a86d30f1252a43e580d5155a150434088bd065608fc17384c909ce018c55f83f105090356c5c831f01aa2bdc00a98070a8202d40dd88a9072e61ea06aca7501aa2b8429d86dd2762232c432998f157e516c55640d5833a13343698789281a150499f999b037629d406a831f016906763e599f5002a1e9c589819d157e52d4580981914e90746478931730662ab20e4c1c50b01071e1f48abe8373669c70140fb81f652ec0f641b3805a00120d6c3d50e861e1c346889b2e6d069e3b8856b002d021604291090b1a44120cbc1bf2c95062e0d6986d085e10d49194077a28a48ec7c9923d00ee43da0c4d02703f2442a0c0c2ef15562a1c586845314e505fe3a28763343105ee02386f5042105e629b92be82ef2db462f8d3f0772511c4749813197905be42d838281a71b4c06941679962177c65e41658212057e0b293d4804733ac004c0f319e2057c677800902ce008c664853b17ba1b7c3a993b11192211446582ad0c622a9c0b78cb30f0e0fcc1a283d30a2a65920b7c0f30d5633c20b3cced0ea6059c659998f0bc2337a004c0f319e2057c6778ced0ea60024553816719660fa49e341678282000c621400981e633c400499151992178c66a415f81e633c40acd51b0165055e3e5801281e703cc2f68aa681e703cc2f48d43199105461c99867264100fe35a82bf057a00fa00cc66d0031053eaa4822e82975a3ca7341338aba1392093d80708e1049630a80750bee10f208fd87922f9045eb20836a8217042c6c685db1b05042e2f185dd1b590426a1b846f0da24f5428484b92ca9034e26480d2804b009417840e9aea203a204fd64b0b0215fc04f865881ff1324a1b9337099e1bbc0b040678656019a077c3ed0c9a004a074c65f302a196a06ac0630655031e3b49968802f1e3400b402d8c9e00b2042c14b0d750136042804c80ef163c03b40238012008a062c3fd0a4d02ae3c580d481271e1c1e6407180de047a030c78f0a0d017e1bc8460809b11b412e97c4809705640af8569024e1392024c5df0bd22adc99e8ab28043059c024401380264b1430192c880270624026804b0b12004c88a802121565dd472a404d809616248d28013222a078c0108e552155012ebbc804c80430134030804d00e24b0c08481812ee6004c88a81170096017c01092b880bf004c88a8577258a0edc0204021809a070c7d7808d2592012c0099115022e1ddc00991152ebe017c077814f02a2492c1db8071258601340099115096e042c092802080974b24409881f009a012c0099115022e02342e44071a592004c88a807122ae045c02681ef0b7e070c0558fae80ef07bc2d04071836e0132030c1b722ad004e009804da8f64692009d2c90026180c962404b83863eba01cc323063e0182009c1790312004c0ab96868027062425b89e1021201148ab81790b3e16742c4817b02b208141039031256605fc00990ab2592065c2df807125664af4941817701fe19c4b7992cb243a0ddc3228ce0802740c404981d5021212dc95e81310072001417280e9018a004c3fe849d10124b2c09982a125060b648fa4039a57a0a8c07f86990ce201dcb79928325964874a3783770f5d) (ReplayFast.packedGroup 6 0x4600c805700120e4c1ee8747063e1b0405784f1005a1dbc376834d0ab6004433d867d01c100b63b786ed063e64545ef804f07de648a008c05700121d1c18f83930d8202bc27886ed069a1dbc2ad8661003200042a080111a2616cc05280ac80231d1c18f83930d821b74c2196b70ec232ba007c5410071002600782b100ae00641c99927012e0024c8a8bdf07de2ef4cb08867063e0cb45f040098032015c0078393324e025c3b7800105621e1c00485b32ca65e44c81832b182600b46078c010d823b6436e988301ad00261a6839b0ea20d3400c8057001e0e4cc9380970ede1bb4000878900120c3cb3094f72fc201ac1999329030a004420f86ad2cca01940c5825d0f3e115408794f50c2600f41d184f70591004602b80190a82304cb2985db1835002600c800f0726649c19c87870e8e3becb298009065648ec00e805d0901002602b8019069a003c1c996531df6025c3b786ed03aa107c94483f1017e0c7c4a480092476156c33e8010817f0ce43c3874719c6017466c40ada4de4fdc95140a5814a5c1cadf93f70aa60a42052d23b0ae20b9c94d4097812e0e4c00783d705620ce43a380a5063e1b04c5180af19ae4c840a888e911c608744208865109e611c1d8835b015a063409881ca814b025c052875f0ec236ea052c09700ae0064007800105621e1c052932117e236ec6c186610cca594c30d86e31b6a36b4a5e943708b20f9c27685d30fb9029604b800f00ae006400083d705620ce447188650762063449a810a812f0e4c00799270032015cc8a9973000200e42a08c090bba306a01cc0392712187a049d337286e11bc0f287170afe361c23a4059a66e1194074400f80ae006400787630ec20164c028b5480b30754c90400f87a20e4c19c805700321d1c1a68059019e025c0078131014a0d6a007c01900ae025c1c98747069a024c5f898cd0cc202fcba8800f314e2e52049c01900ae025c1c9874711d2238c45d884f06b2090c04940cf8bb6178c067405987261d1cc028257122e15ecbee99172e720c6418d8661048605b443393af0ea6254c3398059022a1fa2067c0012ca62e0a049c0570032000406787533166150404940cf817e015c00c8001001e2e0499b818707cd003e059800f27b502fe330866d275e1d4a052c85511d62fc4c6686610cda1d4c9d79751314e2e54c8a8b26812f2e5cc8a8b2881274f6c5c0405781261a9402b809727da2d842ef8092812f4fb404980570af2024c472804f0726015c00c81d502ce066419b83fd0b12041c27886e10eca153c4818e5510a20442049d9e527da025c9f6834d012605dc6a64093a7da17f40498245019e1864cef83cf017e015c1a6803507260064052874d04ee092436384e1115e0ac4330885310820b5c662871f09d61b5c32d975122de47b41158229093d024e02b834d006a1d4405f99df079e033c049824519f1024e30c83930e8e1d7c33294d3340e024c47488e316fe1564a23884f0d8a2e74a73835b08b204c44d940cfa7da1872052c75b07261384457885508b223ac4318068812f0d3426f405d8ec215641294057aca60062024d5a7064100962c081d30afe15840a74019809200640948024807336c41da40198032179c02b998f0032088c1c9802500921d1c01c8b5f07a20fd42208877115a63345ca869d00b900e600c8223072600941ee8141129200e469188770d9e1d3cc2a805c80af0064111839300ae025c5c880a516bd025e0a085e11a4101766578141169d015e00c8223072600941a683e911be601c01a83e70a7a174c1cd919906964a7201cc3dd063e111a012c01904460e4c01281b107a2239c02e4025803200942f0834d02a600d2012c223072605040528ba2802356e40084019af22012404b803900921a0445e979107260d343c480190a820094067940701fe0b9a012c57104424662008c32b0dea0b6c3b7855b0cfa03dc02b88b9004a033c29e857100223e92067c6b32329006601c83132f220e4c3a3834d00320f744a4802331462ae4cc783e9006a601c93f85d315950066318875300321d8c53140198cda09440a5801911d2116436e88bb14d21ec422e8a670a6a1b4c9f940af8ebe033a01cc0492f2200e4a5a8005012e150418f80ae80735e440248393012e003c01c80af07ba0c7c4a4923300460fa4c518ab8815f18c43a883930e8e0d343a98a630cda1d8c498814b11c611642be95090aae00d43c288d680730124bc88097001e1d441c9834d0f121b3c46f8657079e02bc18f8a6512162434531830b30aa219c43b8897119a553ca0484410d221a4c34b82250072299c07f9437340229a201cc3250a7a1c0c2068675007102be91e923b0c22183c8be923929f211bc1a540978ea229cc55583dd012e1b3c46f9855056a2af204bc33714e60f741c98aff0492681c2708b05109a1bb43b796dd0aa24794a2d83e91579014e22f800480934fb40298049012d02961e8818f00b90126024839300a6677c1e780a5015e050402e818f175102be05280530bc234da052d9df079e1d44024839300a6157c49a818d037e161422c805d014a21dcc828cbc814b2db4443932f33ca34fa02ec3f51915014e2f6804902b6014c9f680a50d9e0172052c393069a2ae4124839b084a011c8f391932f4e099202ec0530092056c1ee93ed0e9e0e4c54e804730aa)))) (q (q (ReplayFast.packedGroup 6 0x52007c3ff0125001e0178751001e00442ae8771003262e400181490d5e586c46884371a7626cc0038cb70d7211640c894f507220bd200cc02f001e00442ae875100320094c0383e90036150418f81290392037404840258aba1d44012802900361504a7881c90cae0644c8340298ee21d4401688df07d20f241cd80ab01ce1504bbe82ef0c8e00246348a97191a174c0c44025876a0094bc0800101a60e6c177801b001260341e08a970c8e0cac03e9872804b1dc43a8802d004a237c1f483c901ce1504177800918ee177464640258a96006c2a0823e80370bbc0048c588033003c01780110ea200a2008c0110ea2029400c88df07d2150418f998502c60e6c00d8e51004a00e40cf80c3278e0cac08f403987d261dc02181cf0656030cb08850e804b0fa40e181b730ee0cac03b401b8ea20fa4cc283210b0201fc04389c5033e569a008d8b9000605241f58d27068268d4012400f805e003c008801b3172052446880252e5e012200dc02d0032030c01c83d305624c74138833918f900461e982b10002004402380190a820c7c360801b00d200f430c80a1005a033c63e403d98fe00246db401b80321b0400080470dba0c7c158878707ce152c25f8d470a72232c1ce8ee127ee058c77b401985de00246404011805a62e400183eb07ce152c6d68d830ba605e2007c3a50ea215743b8800f317205241f5961b11a255144d980070d36064409385b9002254d404c974519420732008c02d020603aa007c00f002200240168129191a178454b400f80220024c8a807d2d52311cc8a832b00021dc42ae8541001e16a45ef8207016900461da83350ee21574177803d0a82006c00c85a917be081c00840d3800204a2053c7ab006b0ffc3d580a70012177c01a40a781a61eac9f6802d014d034e3d5802d0bbe00d400480d2814f177c6294035805a0054cf28034812f0cac0d94093a7da025a034c65708de4cdc084809300d206f2012c75107d623440a481cd138a0c3c012402f8bca176c016802f01c21b4cc5c80cf19122cec0538c8d063e1d842d9835706de19b44a888e918e6116445d839927e5033ec5c80ce81c300bc01680e1069a00d2070c0e1005e00b40748c891676319400a8c8d063e0d5c33688e911761ec2074c5890d5e0fac3e5802d2622000c0a486b91b9a03a49e9964b0afe18fcab484591baa0e1c2a240e9805a37346b283eb061e59844e2817d022e4ca41c3824329ee18b46ea40e181c203a401699f5002a32341cd843d0b66150495340e9869a00b4017803481c300bc01699f5192200b46e98d6717520d341248de10a7a0c7c0029407288a47f2017c0e101d203b40168ba505de0c7c0178ce481db03a4367961b002903a600480e10d9e00b4b0d8b3b191a628c62040e181c2237c004802d11a2314a070c02d11be34ca069c245188103460898df10269033e016803481970484bb182c681872bbc0048a92817f178c2ee8dae816317846d740ad80122e62052cc51001234a204bcc5f0012353a044cdc90012321a016d653005901f606580090575011e63880091b0900b6016997b0da601f40239311099a1b4ca599661061e1d442af977f08de4cfc231957f2fc211a413281c109f5011e0e3802da96600b4cc78089008e152c3e5816a811f00241774047b31e01f402380d105de00245a08c591c522aaa044c07d29660d8c0048e3c808f00b4a598047331e01f45488913122229845468a9705620f4c3c386dd0a760c7c9d886c11196234c432883d32ca1f7ca9583ab308e12fc26184c708860cfc19e98f1092501f61f599dc808f002400dc01b05dd00b6cee83e9005a0fbc023994502f61bd41af402d87de1aa401687210f3a1f04a5c81ab008d00b61f484d90d521ad435083ef2966011c5ef807d30a64d5cc1f802c80fb0d7c1084047908e011c201825480cb1f2c002405d87de474ca67843330d24aaa02bcb130bd6369a027c065063e1b0436d8023303e60cc3b483fd120a240c4808651108222ec42d87db2762129429f804f07c25ff402e8885144a247c38882af09d20e3c1c698e700ad0196011804f0d820c7c3b483fd0ca21b6cc19890511764ec425289070fbe240c42d8841303e0f84bfe805d144a247c221871105660abc1c7838d01ea639c3f187f1104e02c40e8404f8046607c0ff804f0f5601941e9815680cb0c7c36d87ab0046607cc1989051176000c62a99cd32a6319a027c6db079e013c0328023303e666464c83e918a901960799833120e1f7c4808865120a22ec420804f07d60f9451980891a79013e02783cf0046017618f86c10db61e0c1cf891f30661da41fe838f120a240c9d488411176216c3878711144a611c9d898e701e228fc0478e432ca1015e3f1867705a1013e027873d07ca0f3c0798e1d303e0052027c2ad05620aac36d83e9009e015c9d888c9262e22ac01140578f1214ec29e8d1701a6342a01ec2710073513403e402f871200ba016c55f2fde001c06140198002003c17740118ede543c177990306560aec048400980ae0064355800900ae006400080111a3600b4cb985dd1a6100b600c80090022349c2ed96531a61004602b8019000200240088b5d005a178c5af402d80022d74cb985dd16c1004602b801900020e4c004874707ba0c7c3608949015e13c401680111a46345c99096b501ad) (q (ReplayFast.packedGroup 6 0x1dc499e997d01f624d40d28045025600ccae885af095a037c02d848c813f006c03d805e810b006c03d998100bf179c02f408194d6109c53a405f96be014402f407b80f602040428a60812f52cc59b4085a96617ac59b4081800e55bc3a5802d00360204d26887710ea216c3ed958b0f2a557ccbd80968103006c52f83bd14e501ee0d5813480a7594c01cc01b00722cec5d2805314da0e243a5802d320a21dc43a88ad0fb65ffcb9b83a90cc250dc3144053807203d40ec8019000e5f0a01cc01b005a00e45b083f1174a1d0c34f84270722282c5918b9110ea6454220822314d900e601683e501ea004a016c3e100f6020401680031746177c5e0402d80f600b41ef83e1079e00e459d85db01fa0f240424039805a63ec01c800700f60f840298a7514da1d0c09d85db14d5014e0168007086e01ec1f085e10bce15745c84039805a00e403d83df07c22cd45b998fb0bc2299a01cc02d01020d043ac807b0072001cc7d993b01ea047c0ec80530be604cc04b4039810201ec1f0809f000600e204fc08100f600b41e780ab013e2e12055c02f06820f3cc72819f2a6e11e460180050876474c0a49a34813f0d043ac814931921c2c2ae96410b01020603d83df07c22cec04080858bc22982040c3df005a0f8403d8b3b0baa00541e798e5162e006c1cd839107f2020420e928a810300bc955407b805a0f3ca8e402d805a04dc03d83d507c2177c5b6402d87aa0f84ad6807b16da00b4cb985ed14c900b61e785ed022e0684016407b87c20f5403d8a650bd62d7453294b30bc204da03dc3e107aa01ecb298b6080f70f541f085dd00022d72020c391084e0102031d3350029017e02f8aef00c6594c6d7406380be2bbc00085dd1b09017e05885eb29663612025c6f5009501060209a128097001c20840418ec61d0c1ea83f10676282c42b81ad10b221d44cb837f088210fc08c8041044e184414188190336212a014cae101d62a8456b842715650026111810f2339001e003800900c6179c2f185db154252cc5524009800e018c2b38001344d001e3b8809f0f02034c00381952cc20c3caa698c901ea018c9f485e7065200a430a8005221e3c240eb85951c19001e03185e70012106c3da80d30166001a004c00901ea5db2004c00901ea52ba004c0d30012012c1cd83e501ea54c2025c04b0ede017c13e81970789017e07a805e8097048c06980630ede1dc4398955b078e012c39787210391012e1cd8125016e124404240098246018c3b887310e4202ac02596d12696020403d958f06520bfc2d9800881a710740cf80f50a49027e04f841d00c61cbc2f385e30bb603ac99d80d2813f018c091809f0002049a04fc12300c6027c2ed80d2813f179c0314093866e4cd419388f71caa05ba031c771013e1dc407b80630ee203dc070874701e21dbc04980473162024207bc77101ee025a07ec3e107be2ce207bc7710e62532cac783e5079e0e6c0b1845b0356067c0dd934b01fa03dc6699a210baa466207ec7970cd617545c840f788b623dc47d88510fbe64145498ae70296175472a910a813f64ec04bc0f5012d01f60ee809f19220f9403e8ba907c2055a04fcba900fa0f7c0a788f710a2339c19b838909c2374c03e83df1bc203f447b88ad17520c7c3a5834d01ee379407a8393025a05540028ddb0de24fdc7848ce702a2559cbff814b127a1b442d886610262155c04f41519bca01f41ef8d4519cd053e99a807c82970cdcc6e41418062177c0ec40399746175401c407981fe01e209bc3d5041504d61f29874800f001c0c04129800e06e200fc007003d00c60038030819b001c0664127800e3642090c0070c99047e0038136822f001c4914115800e6872088c00733b5043e00398408207001ca4140ff800e2cb207bc007290103d600387cc81e7001c67b40f1800e3372077c007183d03b60038c1681d7001c57140e9800e31ea073c007178503860038dc681bb001c62e40d3800e2be2067c0071945030e0038b14817f001c66740b5800e3412056c0071a01029e0038e04814b001c58640a1800e303204cc007186d024e0038dbe8123001c6e1408f800e368a044c0071b51021e0038e0280ff001c5e3407d800e379a03bc0071bbd01a600383ec80cf001c6254065800e32aa031c007190901660038b448093001c6ab4047800e2e6a021c007171900f60038bb88073001c5df4035869200ca017c0070f9100b63ac81490b160732014c06305dd006e01680290036000499e86fb14c5006e5a685eb005a00a453199730035005e3ac801709061282016cb59006a298c0168b4f005e2d4499e85ff169900d60168b4f005e65cc5a8402f8bbe2d62016c5e516b100a65a785e3169a00042f38a62804b000c00c401b8bba2d4200cc00701dd00463aa8058801f001c3e48066801302fc6c785db1b09001e00498b90032001c0478b408013006c00c8011001e001c00082ef00122d043ac83eb0292157432b89b30322128200dc019000e00b45d185dd17110066008800f003200240948007005a2e9400780010bba2e2a00cc0070006004400780d3166e00b42ee8b3a8023001c0178b97002200bc00380ac8023000c59c400f806a001c1ff8b4700122f12003c00707fe00bc05380070112677c2ae8751001e0c7c00587cb00ca0724a5494070e11003e007808f0cd2) (ReplayFast.packedGroup 6 0x405687470eba5adc057866101e6541431c863d0de21a8423384a90cb600a433880b9035d00d60038038803f003401a803f0082001c0228a9b0e9600b4b1088f710a22ac4aed8243115a2c4cc098b03266e007a022c035003b0104003801c808303d400c803f8006003201ac041008a279c0814001806a00fc30a9653000100fe01f94b30bc210f201fc5eb00e900d601a86150bda616a01ad85b00be350ccb980750bf6058a000c0010b3100c63a58168805f25ec031401d8bda177c06a4007800e0072014c3470069007606680d300ae003407f831f0065005e16d80c0802300b49ec4007800e047a006c01d0bc200a40068011007e000400e80170062034c0178cb70516332a017c029001a004400080d3006200fc00e8017005e346c0168a19272500c60009915003a1774604402f8bba0072008c02f034600a4006804b05de01440178ca5002e00742ea805319fe12d42d8838b066e1d0c2c4803f17821e4c4c88093064e23e40088def04ce04c444c875528fa00c422c868f2f763692029c017003a238c3ed8d392aa2177c008405185de1d74ab08cfe8097012c1f28017005a055a025c1a3005f177c00e400d805200742de800d022a0362014c01d0052176c5764029803a16f40148001021500a600e85bd014500466bb80111bdd007601794b3003a00a42f385eb1b0500a6025801d0051012eb29802e807f005caaf8017002255c2017c01d1b5a0bbc00b874300a6012c054806c803b0bbc029803f003a2bd400b802d0e860e449c8806a803b014c01f801d1bc20ff400b802d00a22e8c365802f00de323438e8dd50b6a0bba037c03f003a37840288053002e1d2c06280c706264eac6c6402f807e00bc0ec401d80a200fc2ae80530ee26454c9f843718361bb46468dd51746007427c4051802e00b401f806f1a62014c00b806d11e2154405d991515ea0144177406f84c600fe02989e7007e03d4cb7403fb2e600fc0d185ed0a3100fe017801732e606ac99c933f0a960bbcab083910b5a0e6c01f92a12556183c0ba405380a6338a035c01728e61e546e686c900d501b600b9473349e3734035c0111ac9014eb298aaa80532bb42f18028809700b400b403f8066005a008d437266e014c237801103ca15fa008c06b007e012c02980110d520422008c46f10620042035c05300964cdca1b82a108de1b44264816127aa142432986ef1b661cd41b3405380a6132499b9437054205140af4053807e531c085404ba66e0964a1b82a108de1b4402586530afe1cd42b1806d097601bc9ea8509020a027403581e526e2020a025d33704b250dc1508143028e01bc0b2403fa66e50dc150846f0da21d5402580530682096438e81610d0e079470b8dff0972572c01f812f06d2047404d83ca80a7012c3c7855d286e4cdc3aa817303ca0b7cab2404b8aba1d5499b943708de05cc15084bb136616e40f2814900d61dcc05e81390195005e00b807700961774047404b802e012c08880868097005c03b80010bc2029200bc1b100a60294025856500f6021c3b88aab0bd6088c0479339031a04f400b80ce80f7014c2f680a480a765cc025c053010201ec05280850096021a042c091010a17c403b408581020e940d84081810204a4177408180f60294000808f0bc6024203dc1d50122175c17780a51556053407a81012e5e258a02fc5df0879016e046809505a9012629e853b009100360068de10bc22c3a02bc0f50009011602280c280ab029c02a8de50baa00b4017801307ca0e6cc2d92aa80ab029c017802d00260f945e28015266a23e405381ab2cf623cc2e68d79097a134c2ec8da700ae3d2c22782b8808b0114029c0f500f101160668041814a00e600180f5003100a6550804101d600e456c85d5005a1e5c47b88ad10a22b8402297ff0cc203ac016855d15c200a40298a910eb20d041f284e502ad014e075802d003e50dc56d821f14d100e60228ae100722a442ae802901d654b400f8aa08073157401487590682139401c404595ae00a40298007008a176c56c404595c203ac0168ad70052157c21b804480a72c94572404181d61d0c5704029808200a2022ca91264201544718adb0fb6531c9918ac480832acc02083f1154101060228ab301d600b43c0805315b2175438a804115221d2c19c955329fa23c42e287eb15421d8c570404181d62a84001804115c1014e2c48ae501d600b42de95110c022b8456288a50e86554440488f711e223ec42885510fbe014c548842309ea2a82029c33907265324220975306b501160758ab30bbe2b64a888ac514aa2a8201bcce5144222ac2098dd70dce30740838d8e806701142f68037006624d40d585fc806f01142f08045006e17b403e4037806e1784022c05314d6011453c85db006d014e0228a79006e014c022811514f1014e2ee8a68808b1eac2ef8a6d14f2006c0228a6107b2279c53240458b5600e60d5951e806f00e4029803380f6006c022805f034e1594a5b801b008a0fec111803300f600b4034919f084217ac02d803716b5016e0868096808b006c03d802d14ca01142b294b714ce1764ac688f10aa2239caa7404580f62994040801a8067006c03d803314ca020403d80330616299410e801b005a1594a5b8a670bb2563447888fb0aa21f7caa79347031a108c530403380f60214210809f0aca))) (q (ReplayFast.packedGroup 5 0xd400180110f960054024854b021e00a200ad93d14dd002e0088003006a002c07480bf0112607c021400b802a00d429d802f0f961574001801108326494c7287290002002c0e4801b00fe00ac1fe97072b7e154c968401781ba63940008058802b004401a8015013202842f180ed32e617d4077401581ea005a008c02d01ca690c478931711f222ec00881592ca61af406b831f003660cc2ee807c80230564b29802d002a1f2c0ab80110e96000c0008b3a802305643e59653002a0764b298159002a01f40169a4311e24c5cc1980210022056401681570f96594c00a807d0436566c000801a802300b4d2188f1262e60cc9da87670022041c6694021aca6056400a807d005a0084d2188f1262e60cc66340218e96000c6394011805a1af4bfe801119c10056010802d0d7a17543cc88f1262e05640ab87cb00620f94c928001003660cc5c785db27561a3c00a8b9c80630564017c7cb004900ae18682e70115008600180210baa01a40908157065617842ee801f004e0bdc92340218b7a0082014c39b2541008e016806507ba01fa010c0070f96050200cd7a72b71005608380f8800300fc1f7831f000a1a049fa8019000e055436083cf074a00047868f09008207540c1819f3062454cd1d83350e6200ac8f8801507fa01543b1802100ca1d1c09f807d004617143f6896f108205c402d80d080471d1c7848f0d079e052c852884d038a250c2e0805c80431d8c01d80010d020c7c360802f006204b447c88f711f6210442888ad11b21f7c49887790236111c330828d0cea230c02d819301a2207c0a5899b193e326c02687e30de2196c0718670802b0c7c002868127ea000400c8155079e00fc020819f306200ac8f8833522a6060c0ea8f09000e005c1d28015082e313405a802310de0c9c0ae88152e36443a00ac04100020fbc00a80ad00ce259c014804e802b1b6c01d801902aa067cc188731066a1ca4000831f000a1a049fa91531e123c3401780312dbe5ed447b88fb094a0a343ef84470042443c03080db006e0054620875d00e500de36d97b511e24c5c02285df006d01163ae86090c41008e0cf9831066a1ca41f79a3b030607540008007063e0f3c1d28417189a015405a886d049200bc0968327103e008c47c8cf902261bc4083819300e233441598cc50dba256a020c001063e001434093f50032001c00f840307f602d401788fb0fbe111c0f081db221e50e48a9403f863e001434093f50032001c0aa803f0002007c94782f92a4a40ac0f99152807f1a049fa801908320004947402987ba004cc0f831f000a1a0400c81550d821b6c201801f033e60c439487310056) (q (ReplayFast.packedGroup 2 0x443d5800e80070c7c07a8005002203d4b2e800b003e006400180088023002c00e8000800f000c02c4001800600e40058007002200b43e580010065004600387cb00fe008c000c0010025002e005802700221f2c03c80270f96009c0018011004a0e94c7293ab002e0f3c000831300fe032400d400b8016) (ReplayFast.packedGroup 1 0x34005801f00020044001801b000a039c00383913066240c456885b0806172c1c287473002011c13398cd0cc266a401e40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37346 : (runProg 6 (evenMask 217) (s37346,get4 s37346 0) p37346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37346 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R Z6942 u110 110),(R u1 Z4 1)⟩,⟨Z733,(R Z4608 u120 120),(R (R Z7563 u64 64) u110 110),Z733⟩,⟨(R u32 Z1562 32),Z5259,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2427 47),(R (R Z5870 u120 120) u124 124),(R u47 Z2427 47),(R u47 Z2427 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3635,Z7093,(R u68 Z171 68)⟩,⟨(R u4 Z973 4),Z4925,Z7695,(R u4 Z973 4)⟩,⟨Z1799,(R Z5386 u120 120),Z1799,Z1799⟩,⟨(R (R Z2714 u120 120) u124 124),Z6262,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,Z7236,(R u68 Z371 68)⟩,⟨Z1167,(R Z5044 u124 124),(R (R Z7839 u64 64) u110 110),Z1167⟩,⟨(R Z1971 u110 110),(R (R Z5506 u91 91) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2878,(R Z6518 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),(R Z4254 u91 91),Z7425,(R u68 Z583 68)⟩,⟨Z1364,(R Z5139 u86 86),Z1364,Z1364⟩,⟨(R (R u106 Z2185 106) u110 110),Z5720,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6791,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,Z6980,(R u65 Z25 65)⟩,⟨(R u48 Z767 48),Z4646,Z7603,(R u48 Z767 48)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5291,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6002,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3729,(R Z7124 u110 110),(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),(R Z4955 u91 91),(R Z7722 u64 64),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R (R Z5412 u120 120) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R Z6334 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4097,(R Z7277 u64 64),(R u65 Z421 65)⟩,⟨Z1198,(R Z5064 u86 86),Z1198,Z1198⟩,⟨Z2010,Z5551,Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z6578,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4322 u91 91),Z7447,(R u78 Z629 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5167 u86 86),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2230,(R (R Z5747 u120 120) u124 124),Z2230,Z2230⟩,⟨(R Z3205 u110 110),(R Z6828 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R Z7026 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,Z4702,(R Z7642 u64 64),Z859⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5319 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2613,Z6074,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3806,Z7165,Z281⟩,⟨(R Z1070 u86 86),Z4977,Z7757,(R Z1070 u86 86)⟩,⟨(R u53 Z1879 53),(R (R Z5450 u91 91) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6402,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4144 u86 86),(R Z7319 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1268 121),(R (R Z5084 u86 86) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2047 48),(R Z5577 u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R Z6670 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z686 78),(R Z4411 u124 124),(R Z7473 u64 64),(R u78 Z686 78)⟩,⟨Z1485,(R (R Z5189 u86 86) u120 120),Z1485,Z1485⟩,⟨Z2302,(R (R Z5811 u120 120) u124 124),Z2302,Z2302⟩,⟨(R Z3263 u111 111),(R Z6877 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z7062,(R u4 Z153 4)⟩,⟨Z914,(R Z4905 u86 86),Z7667,Z914⟩,⟨(R u106 Z1740 106),Z5352,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2666,(R Z6154 u110 110),Z2666,Z2666⟩⟩,⟨⟨Z330,Z3858,Z7196,Z330⟩,⟨Z1134,(R Z5009 u124 124),(R Z7813 u110 110),Z1134⟩,⟨Z1931,(R Z5483 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z6469,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4190,(R Z7387 u64 64),(R Z545 u91 91)⟩,⟨Z1320,(R Z5107 u86 86),Z1320,Z1320⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5678,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3002 57),Z6742,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z711,Z4522,Z7510,Z711⟩,⟨(R u32 Z1515 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z5834 u120 120),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3341,Z6910,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,Z6953,(R u1 Z11 1)⟩,⟨Z739,Z4616,Z7572,Z739⟩,⟨Z1566,(R Z5264 u120 120),Z1566,Z1566⟩,⟨(R u48 (R u47 Z2459 47) 48),Z5954,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨Z175,Z3642,Z7102,Z175⟩,⟨(R u4 Z982 4),Z4936,Z7700,(R u4 Z982 4)⟩,⟨Z1808,Z5391,Z1808,Z1808⟩,⟨(R (R Z2718 u120 120) u124 124),Z6286,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3903 u86 86),Z7243,(R u68 Z378 68)⟩,⟨Z1177,Z5050,(R Z7848 u64 64),Z1177⟩,⟨(R Z1975 u110 110),Z5523,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2884 u64 64),(R Z6529 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4282,Z7429,(R u68 Z590 68)⟩,⟨(R u32 Z1395 32),(R (R Z5144 u86 86) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6800,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z6990,(R u65 Z29 65)⟩,⟨(R u78 Z785 78),(R Z4678 u120 120),Z7621,(R u78 Z785 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5302,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2580,Z6022,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z219 65),Z3775,Z7135,(R u65 Z219 65)⟩,⟨Z1018,(R Z4961 u91 91),(R Z7728 u110 110),Z1018⟩,⟨(R u68 Z1848 68),(R Z5416 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z6350,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4106 u120 120),(R Z7282 u64 64),(R u65 Z428 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5069 u86 86) u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2024 u111 111),(R Z5556 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2934 121),(R Z6598 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4354 u91 91) u120 120),Z7456,(R u78 Z634 78)⟩,⟨Z1459,(R Z5171 u86 86),Z1459,Z1459⟩,⟨(R Z2238 u111 111),Z5752,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3209 u110 110),(R Z6838 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,(R (R Z7033 u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z882,(R (R Z4710 u120 120) u124 124),Z7650,Z882⟩,⟨Z1659,(R (R Z5324 u91 91) u124 124),Z1659,Z1659⟩,⟨Z2635,(R Z6086 u110 110),Z2635,Z2635⟩⟩,⟨⟨Z304,Z3826,(R Z7172 u64 64),Z304⟩,⟨Z1088,Z4994,(R (R Z7765 u64 64) u110 110),Z1088⟩,⟨(R u117 Z1900 117),(R Z5458 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z6418,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4158 u86 86),Z7337,(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1280 121),(R (R Z5088 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,(R (R Z5581 u120 120) u124 124),Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z6694 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4470,(R Z7478 u64 64),(R u78 Z695 78)⟩,⟨Z1497,(R Z5193 u91 91),Z1497,Z1497⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5815 u124 124),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6885,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,Z7070,(R u4 Z158 4)⟩,⟨Z935,(R Z4910 u86 86),(R Z7674 u110 110),Z935⟩,⟨(R u106 Z1749 106),(R Z5359 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2672,Z6174,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z340 4),Z3862,(R Z7201 u64 64),(R u4 Z340 4)⟩,⟨Z1146,Z5023,(R Z7819 u110 110),Z1146⟩,⟨Z1939,(R Z5494 u91 91),Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R Z6478 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4206,Z7402,(R u4 Z554 4)⟩,⟨Z1331,(R (R Z5112 u86 86) u124 124),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),Z6749,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4540 u120 120),Z7515,(R u47 Z715 47)⟩,⟨(R u78 Z1536 78),Z5224,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z5854 u124 124),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3355,Z6920,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z6964,(R u1 Z15 1)⟩,⟨Z748,Z4630,Z7579,Z748⟩,⟨Z1570,Z5280,Z1570,Z1570⟩,⟨(R u48 Z2467 48),Z5970,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z182 1),Z3649,Z7110,(R u1 Z182 1)⟩,⟨(R u4 Z989 4),Z4941,Z7706,(R u4 Z989 4)⟩,⟨Z1816,Z5396,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z6302,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4057,Z7251,(R u1 Z389 1)⟩,⟨Z1181,(R Z5054 u124 124),Z1181,Z1181⟩,⟨Z1984,Z5530,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z6534,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z619,(R Z4302 u124 124),Z7434,Z619⟩,⟨(R u32 Z1401 32),(R Z5157 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,Z5730,Z2198,Z2198⟩,⟨Z3158,Z6816,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3500,(R Z7000 u64 64),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4686,(R Z7632 u64 64),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),(R Z5308 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2598,Z6038,Z2598,Z2598⟩⟩,⟨⟨(R Z250 u14 14),Z3784,(R Z7144 u64 64),(R Z250 u14 14)⟩,⟨(R u53 Z1032 53),(R Z4965 u91 91),Z7739,(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R Z5423 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z6370,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z440,Z4114,(R (R Z7289 u64 64) u110 110),Z440⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5073 u86 86) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2028 u111 111),(R Z5562 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2938 121),Z6630,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z641,(R Z4366 u91 91),Z7461,Z641⟩,⟨Z1472,(R Z5181 u86 86),Z1472,Z1472⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨(R Z3233 u64 64),Z6854,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,Z7041,(R u68 (R u65 Z116 65) 68)⟩,⟨Z889,(R Z4718 u120 120),(R Z7656 u110 110),Z889⟩,⟨(R u65 Z1692 65),Z5331,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6110,Z2646,Z2646⟩⟩,⟨⟨Z316,Z3830,Z7181,Z316⟩,⟨Z1097,(R Z4999 u124 124),(R Z7786 u64 64),Z1097⟩,⟨(R u117 Z1909 117),(R Z5463 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),Z6430,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z515,(R (R Z4174 u86 86) u120 120),Z7351,Z515⟩,⟨Z1300,(R (R Z5094 u86 86) u91 91),Z1300,Z1300⟩,⟨(R (R Z2080 u112 112) u120 120),Z5654,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6716,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4498 u120 120),(R Z7484 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1501 32),(R Z5204 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2347 u111 111),Z5826,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,Z6899,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3613,Z7076,(R u68 Z163 68)⟩,⟨Z942,(R Z4916 u86 86),Z7680,Z942⟩,⟨Z1761,Z5364,Z1761,Z1761⟩,⟨Z2679,Z6206,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z347 4),Z3873,Z7220,(R u4 Z347 4)⟩,⟨Z1157,Z5028,(R Z7826 u64 64),Z1157⟩,⟨Z1948,(R Z5498 u91 91),Z1948,Z1948⟩,⟨(R u117 Z2845 117),Z6494,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,Z7409,(R u4 Z561 4)⟩,⟨Z1338,(R Z5129 u86 86),Z1338,Z1338⟩,⟨(R u106 Z2166 106),(R Z5698 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),Z6762,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z719,Z4546,(R Z7521 u64 64),Z719⟩,⟨(R u32 Z1554 32),Z5230,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2413 47),(R Z5860 u124 124),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3373,Z6926,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z6972,(R u65 Z21 65)⟩,⟨(R Z756 u111 111),(R Z4638 u124 124),(R Z7587 u64 64),(R Z756 u111 111)⟩,⟨Z1593,Z5286,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5986,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R Z7114 u110 110),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R Z4949 u124 124),(R Z7717 u64 64),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5406,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6318,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4063 u91 91),Z7263,(R u1 Z402 1)⟩,⟨(R u32 Z1187 32),(R (R Z5058 u86 86) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2000,Z5537,Z2000,Z2000⟩,⟨(R u57 Z2926 57),(R Z6554 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4310,(R Z7440 u110 110),(R Z623 u14 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5162 u86 86) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2219,(R Z5743 u120 120),Z2219,Z2219⟩,⟨(R Z3182 u64 64),Z6823,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3506,(R Z7021 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z845 65),Z4692,Z7637,(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),(R Z5313 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2608,Z6054,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z256 78),Z3797,(R Z7157 u64 64),(R u78 Z256 78)⟩,⟨(R u117 Z1064 117),Z4973,(R Z7747 u64 64),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R Z6386 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4124 u86 86),Z7301,(R (R Z465 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),(R Z5079 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,Z5572,Z2033,Z2033⟩,⟨(R u121 Z2942 121),Z6654,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4390,Z7468,(R u78 Z680 78)⟩,⟨Z1476,(R Z5185 u86 86),Z1476,Z1476⟩,⟨(R u106 Z2272 106),Z5806,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3258 u111 111),(R Z6868 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3574,(R Z7049 u110 110),(R u4 Z145 4)⟩,⟨Z899,(R Z4727 u124 124),Z7661,Z899⟩,⟨Z1712,(R Z5336 u120 120),Z1712,Z1712⟩,⟨Z2660,Z6130,Z2660,Z2660⟩⟩,⟨⟨Z323,Z3837,Z7190,Z323⟩,⟨Z1102,Z5004,(R (R Z7793 u64 64) u110 110),Z1102⟩,⟨(R u117 Z1917 117),(R (R Z5477 u91 91) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),Z6449,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4179 u86 86) u124 124),Z7368,(R Z540 u91 91)⟩,⟨Z1310,(R (R Z5101 u86 86) u91 91),Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z5662,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z707,Z4508,Z7499,Z707⟩,⟨Z1507,(R Z5213 u91 91),Z1507,Z1507⟩,⟨(R u48 Z2362 48),Z5830,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z6904,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3617,(R Z7081 u64 64),(R u68 Z167 68)⟩,⟨(R Z967 u91 91),(R Z4920 u86 86),(R Z7687 u64 64),(R Z967 u91 91)⟩,⟨Z1788,(R Z5370 u124 124),Z1788,Z1788⟩,⟨Z2690,Z6226,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3877,Z7230,(R u68 Z361 68)⟩,⟨Z1163,Z5034,(R Z7833 u110 110),Z1163⟩,⟨Z1962,(R Z5502 u91 91),Z1962,Z1962⟩,⟨Z2866,Z6510,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z574 68),(R Z4242 u124 124),Z7421,(R u68 Z574 68)⟩,⟨Z1347,(R (R Z5134 u86 86) u120 120),Z1347,Z1347⟩,⟨(R u106 Z2178 106),(R Z5706 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3074 u64 64),Z6781,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 Z723 47),Z4598,Z7540,(R u47 Z723 47)⟩,⟨(R u32 Z1558 32),Z5234,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2417 47),(R Z5865 u120 120),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3382,Z6935,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,Z6944,(R u1 Z8 1)⟩,⟨Z734,(R Z4610 u124 124),(R Z7566 u64 64),Z734⟩,⟨(R u32 Z1563 32),Z5260,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u48 (R u47 Z2455 47) 48),(R Z5871 u120 120),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3637,(R Z7094 u64 64),(R u68 Z172 68)⟩,⟨(R u4 Z976 4),Z4929,(R Z7696 u64 64),(R u4 Z976 4)⟩,⟨Z1802,(R Z5387 u124 124),Z1802,Z1802⟩,⟨(R Z2715 u120 120),Z6266,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R Z7237 u64 64),(R u68 Z372 68)⟩,⟨Z1169,Z5046,(R Z7842 u64 64),Z1169⟩,⟨(R Z1972 u110 110),(R (R Z5507 u91 91) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2880 u64 64),(R Z6519 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4256 u91 91),Z7426,(R u68 Z586 68)⟩,⟨Z1365,(R Z5140 u86 86),Z1365,Z1365⟩,⟨(R u106 Z2186 106),(R Z5721 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6792 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R Z6981 u64 64),(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4648,(R Z7604 u64 64),(R u48 (R u32 Z768 32) 48)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5298,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6006,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3733,Z7126,(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),(R Z4957 u91 91),(R Z7723 u110 110),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5413 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6342,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4098,Z7278,(R u65 Z422 65)⟩,⟨(R u32 Z1200 32),(R Z5065 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,Z5553,Z2013,Z2013⟩,⟨(R u121 Z2931 121),Z6582,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4326 u91 91),Z7451,(R u78 Z631 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5168 u86 86) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2235,(R Z5748 u120 120),Z2235,Z2235⟩,⟨Z3206,Z6833,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,(R Z7027 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,Z4704,Z7644,Z864⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5321 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2620,Z6077,Z2620,Z2620⟩⟩,⟨⟨Z301,Z3808,(R Z7166 u64 64),Z301⟩,⟨Z1079,Z4978,(R Z7758 u64 64),Z1079⟩,⟨(R u53 Z1883 53),(R (R Z5451 u91 91) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2758 53),Z6406,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4146 u86 86),Z7330,(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),(R (R Z5085 u86 86) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2050 48),(R Z5578 u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2947 57),(R Z6674 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4414,Z7474,(R u78 Z689 78)⟩,⟨Z1487,(R (R Z5190 u86 86) u124 124),Z1487,Z1487⟩,⟨Z2304,(R Z5812 u120 120),Z2304,Z2304⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z6879 u110 110),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3589,Z7066,(R u4 Z154 4)⟩,⟨(R Z915 u86 86),(R (R Z4906 u86 86) u91 91),Z7671,(R Z915 u86 86)⟩,⟨(R u106 Z1743 106),Z5354,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2667,Z6162,Z2667,Z2667⟩⟩,⟨⟨Z334,Z3859,Z7197,Z334⟩,⟨Z1135,Z5010,(R (R Z7814 u64 64) u110 110),Z1135⟩,⟨Z1933,(R (R Z5484 u91 91) u120 120),Z1933,Z1933⟩,⟨(R u53 Z2818 53),Z6470,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R Z4194 u91 91),(R Z7397 u64 64),Z546⟩,⟨Z1325,(R Z5109 u86 86),Z1325,Z1325⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5679,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3003 57),Z6743,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u47 Z712 47),Z4530,(R Z7511 u64 64),(R u47 Z712 47)⟩,⟨Z1518,(R (R Z5219 u91 91) u124 124),Z1518,Z1518⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z5835 u124 124),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3351,Z6912,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z6957,(R u1 Z12 1)⟩,⟨Z742,Z4617,(R Z7574 u110 110),Z742⟩,⟨Z1567,(R Z5265 u124 124),Z1567,Z1567⟩,⟨(R u48 (R u47 Z2461 47) 48),Z5958,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3644,Z7105,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R Z4937 u91 91),(R Z7701 u110 110),(R u4 Z984 4)⟩,⟨Z1813,Z5392,Z1813,Z1813⟩,⟨(R u53 Z2721 53),(R Z6292 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4049 u86 86),(R Z7244 u110 110),(R u68 Z379 68)⟩,⟨Z1178,(R (R Z5051 u120 120) u124 124),(R (R Z7851 u64 64) u110 110),Z1178⟩,⟨(R Z1976 u110 110),Z5526,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2885 u64 64),(R Z6530 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4290,(R Z7430 u110 110),(R u68 Z592 68)⟩,⟨Z1398,(R (R Z5145 u86 86) u124 124),Z1398,Z1398⟩,⟨Z2193,Z5726,Z2193,Z2193⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6805 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R Z6991 u64 64),(R u65 Z30 65)⟩,⟨(R u78 Z786 78),(R Z4679 u120 120),(R Z7622 u64 64),(R u78 Z786 78)⟩,⟨(R u32 Z1607 32),(R Z5303 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2581,(R Z6028 u64 64),Z2581,Z2581⟩⟩,⟨⟨Z225,Z3776,(R Z7136 u64 64),Z225⟩,⟨Z1023,(R (R Z4962 u91 91) u120 120),(R (R Z7729 u64 64) u110 110),Z1023⟩,⟨(R u68 Z1851 68),Z5417,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z6358,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4108 u120 120),Z7285,(R u65 Z430 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5070 u86 86) u124 124),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2025 u111 111),Z5557,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2935 121),Z6602,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4358 u91 91) u124 124),(R Z7457 u110 110),(R u78 Z635 78)⟩,⟨Z1469,(R Z5178 u86 86),Z1469,Z1469⟩,⟨Z2239,Z5790,Z2239,Z2239⟩,⟨Z3211,Z6842,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R Z7036 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,(R (R Z4712 u120 120) u124 124),(R Z7651 u64 64),Z885⟩,⟨(R u1 Z1663 1),(R Z5325 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6094,Z2639,Z2639⟩⟩,⟨⟨Z306,Z3827,Z7173,Z306⟩,⟨Z1090,Z4996,(R Z7768 u64 64),Z1090⟩,⟨(R u117 Z1903 117),(R (R Z5460 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6422,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,(R Z4159 u86 86),Z7341,Z493⟩,⟨(R Z1282 u91 91),(R (R Z5090 u86 86) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5582 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2953 57),(R (R Z6697 u64 64) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4482,(R Z7479 u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1498,Z5194,Z1498,Z1498⟩,⟨(R (R Z2344 u110 110) u111 111),Z5823,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z6886,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3596,Z7071,(R u68 Z160 68)⟩,⟨Z938,(R Z4912 u86 86),Z7676,Z938⟩,⟨Z1750,(R Z5360 u124 124),Z1750,Z1750⟩,⟨Z2673,Z6178,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z341 4),Z3864,Z7209,(R u4 Z341 4)⟩,⟨Z1151,Z5024,Z7821,Z1151⟩,⟨Z1942,(R (R Z5495 u91 91) u120 120),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z6486,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4210,Z7404,(R u4 Z555 4)⟩,⟨Z1335,(R Z5113 u86 86),Z1335,Z1335⟩,⟨(R u121 Z2126 121),(R Z5694 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z6752,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z716,(R Z4542 u124 124),Z7516,Z716⟩,⟨(R u78 Z1545 78),Z5226,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 (R u47 Z2410 47) 48),Z5855,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,Z6965,(R u1 Z17 1)⟩,⟨(R Z753 u111 111),Z4632,Z7582,(R Z753 u111 111)⟩,⟨Z1571,(R Z5281 u120 120),Z1571,Z1571⟩,⟨(R u48 Z2469 48),Z5974,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3651,Z7111,(R u1 Z186 1)⟩,⟨(R u4 Z990 4),Z4943,Z7710,(R u4 Z990 4)⟩,⟨Z1817,Z5403,Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6306,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4059,Z7255,(R u1 Z392 1)⟩,⟨Z1182,(R Z5055 u124 124),Z1182,Z1182⟩,⟨(R u47 Z1986 47),Z5533,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2919 57),Z6538,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4303 u124 124),Z7435,(R Z620 u14 14)⟩,⟨(R u32 Z1407 32),(R Z5159 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 Z2200 47),Z5731,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R Z3179 u64 64),Z6818,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7007,(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4687,Z7633,(R u1 Z823 1)⟩,⟨(R u32 Z1612 32),(R Z5309 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2599,Z6042,Z2599,Z2599⟩⟩,⟨⟨Z251,Z3786,Z7146,Z251⟩,⟨(R u53 Z1033 53),Z4968,(R Z7740 u64 64),(R u53 Z1033 53)⟩,⟨(R u68 Z1859 68),(R Z5425 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z6374,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4118,(R Z7292 u64 64),(R Z461 u14 14)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5074 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2029 u111 111),(R Z5563 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2939 121),Z6634,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z644,(R Z4368 u91 91),Z7462,Z644⟩,⟨Z1473,(R Z5182 u86 86),Z1473,Z1473⟩,⟨(R u48 Z2248 48),Z5795,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3242,(R Z6855 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3568,Z7042,(R u68 (R u65 Z117 65) 68)⟩,⟨Z890,(R Z4720 u120 120),Z7658,Z890⟩,⟨(R u65 Z1698 65),Z5332,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6114,Z2649,Z2649⟩⟩,⟨⟨Z317,Z3832,Z7182,Z317⟩,⟨Z1098,Z5000,(R Z7787 u110 110),Z1098⟩,⟨(R u117 Z1911 117),(R Z5473 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),(R Z6434 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z517,(R (R Z4175 u86 86) u120 120),(R Z7352 u64 64),Z517⟩,⟨Z1302,(R (R Z5096 u86 86) u91 91),Z1302,Z1302⟩,⟨(R (R Z2081 u112 112) u120 120),Z5657,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2979 121),Z6719,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4500 u120 120),(R (R Z7485 u64 64) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1502 32),(R Z5205 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u48 Z2350 48),Z5827,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R Z6900 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3614,Z7077,(R u68 Z164 68)⟩,⟨Z956,(R (R Z4917 u86 86) u120 120),(R Z7681 u64 64),Z956⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨Z2680,Z6210,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7221,(R u4 Z351 4)⟩,⟨Z1158,Z5030,(R Z7828 u110 110),Z1158⟩,⟨Z1951,(R (R Z5499 u91 91) u120 120),Z1951,Z1951⟩,⟨(R u117 Z2846 117),Z6498,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4234,(R Z7410 u64 64),(R u4 Z563 4)⟩,⟨Z1339,(R Z5130 u86 86),Z1339,Z1339⟩,⟨(R u106 Z2171 106),(R Z5699 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3039 121),(R Z6763 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4552,Z7525,(R u47 Z720 47)⟩,⟨(R u32 Z1555 32),(R Z5231 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2414 47),(R Z5861 u124 124),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3375,(R Z6931 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z6976,(R u65 Z22 65)⟩,⟨(R Z757 u111 111),(R Z4640 u124 124),Z7595,(R Z757 u111 111)⟩,⟨Z1594,(R Z5288 u120 120),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5990,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3677,Z7116,(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),Z4951,Z7718,(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5407,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6322,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4066,(R Z7264 u64 64),(R u1 Z405 1)⟩,⟨(R u32 Z1190 32),(R Z5059 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2004,(R Z5538 u120 120),Z2004,Z2004⟩,⟨(R u57 Z2927 57),Z6562,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4311,Z7442,(R u78 Z626 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5163 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2223,(R Z5744 u124 124),Z2223,Z2223⟩,⟨Z3183,Z6824,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3527,Z7022,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z849 65),(R Z4695 u120 120),Z7638,(R u65 Z849 65)⟩,⟨(R u32 Z1620 32),(R Z5315 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2609,Z6058,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z263 78),Z3799,(R Z7159 u110 110),(R u78 Z263 78)⟩,⟨(R u117 Z1065 117),Z4974,Z7752,(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5429 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6394,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4126 u86 86),(R Z7303 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1248 57),(R Z5080 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2038 48),(R Z5573 u120 120),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2943 121),(R Z6658 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4398,Z7469,(R u78 Z681 78)⟩,⟨Z1478,(R Z5186 u86 86),Z1478,Z1478⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5807 u120 120),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3259,Z6872,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3575,Z7051,(R u4 Z146 4)⟩,⟨Z905,Z4730,(R Z7663 u110 110),Z905⟩,⟨(R Z1734 u42 42),(R Z5337 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,Z6138,Z2661,Z2661⟩⟩,⟨⟨Z327,Z3839,Z7191,Z327⟩,⟨Z1129,Z5006,(R Z7796 u64 64),Z1129⟩,⟨Z1919,(R (R Z5478 u91 91) u124 124),Z1919,Z1919⟩,⟨(R u53 Z2808 53),Z6450,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z541,(R Z4182 u86 86),(R Z7382 u64 64),Z541⟩,⟨Z1311,(R Z5103 u86 86),Z1311,Z1311⟩,⟨(R u57 Z2099 57),Z5675,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2999,Z6733,Z2999,Z2999⟩⟩,⟨⟨Z708,Z4510,Z7501,Z708⟩,⟨Z1509,(R Z5214 u91 91),Z1509,Z1509⟩,⟨(R u48 (R u47 Z2402 47) 48),Z5831,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3331,Z6905,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3619,Z7087,(R u68 Z168 68)⟩,⟨(R Z968 u91 91),Z4921,Z7688,(R Z968 u91 91)⟩,⟨Z1789,Z5371,Z1789,Z1789⟩,⟨Z2695,Z6238,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z365 68),Z3879,Z7232,(R u68 Z365 68)⟩,⟨Z1164,Z5035,Z7835,Z1164⟩,⟨Z1963,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1963,Z1963⟩,⟨Z2869,Z6513,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z577 68),Z4246,(R Z7422 u64 64),(R u68 Z577 68)⟩,⟨Z1349,(R (R Z5135 u86 86) u124 124),Z1349,Z1349⟩,⟨(R u106 Z2182 106),Z5707,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3075 u64 64),Z6782,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 Z724 47),Z4600,Z7555,(R u47 Z724 47)⟩,⟨(R u32 Z1559 32),Z5247,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2418 47),(R Z5866 u124 124),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3384,Z6937,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z6945 u64 64),(R u1 Z9 1)⟩,⟨Z736,(R Z4612 u124 124),Z7567,Z736⟩,⟨Z1564,Z5262,Z1564,Z1564⟩,⟨(R u48 (R u47 Z2456 47) 48),(R Z5872 u124 124),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3639,Z7095,(R u68 Z173 68)⟩,⟨(R u4 Z978 4),Z4931,Z7698,(R u4 Z978 4)⟩,⟨Z1803,Z5388,Z1803,Z1803⟩,⟨(R Z2716 u124 124),Z6270,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,Z7241,(R u68 Z373 68)⟩,⟨Z1172,(R Z5047 u120 120),(R Z7844 u110 110),Z1172⟩,⟨Z1973,(R Z5508 u91 91),Z1973,Z1973⟩,⟨(R Z2881 u64 64),Z6526,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4266,Z7427,(R u68 Z587 68)⟩,⟨Z1367,(R Z5142 u86 86),Z1367,Z1367⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5722 u124 124),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6794,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z6986,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4674,(R Z7617 u64 64),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5299 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2560,Z6010,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3753,(R Z7127 u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),(R Z4958 u91 91),Z7725,(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5414 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R Z6346 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4099,(R Z7279 u110 110),(R u65 Z424 65)⟩,⟨(R u32 Z1202 32),(R Z5067 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,Z5554,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R Z6586 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4338 u91 91),(R Z7452 u64 64),(R u78 Z632 78)⟩,⟨Z1447,(R (R Z5169 u86 86) u124 124),Z1447,Z1447⟩,⟨(R Z2236 u111 111),(R Z5749 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3207 u110 110),(R Z6835 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3536,(R Z7030 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z873,Z4706,Z7646,Z873⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5322 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,Z6078,Z2623,Z2623⟩⟩,⟨⟨Z302,Z3809,(R Z7168 u110 110),Z302⟩,⟨Z1082,Z4991,(R Z7762 u64 64),Z1082⟩,⟨(R u53 Z1885 53),(R Z5453 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6410,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4148 u86 86),Z7332,(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1271 121),(R Z5086 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5579,Z2053,Z2053⟩,⟨(R u57 Z2948 57),Z6682,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4418,(R Z7475 u110 110),(R u78 Z690 78)⟩,⟨Z1495,(R (R Z5191 u86 86) u124 124),Z1495,Z1495⟩,⟨(R u47 Z2308 47),(R Z5813 u120 120),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z6880 u64 64) u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,(R Z7067 u64 64),(R u4 Z156 4)⟩,⟨(R Z916 u86 86),(R Z4907 u86 86),(R Z7672 u64 64),(R Z916 u86 86)⟩,⟨Z1744,Z5355,Z1744,Z1744⟩,⟨Z2668,Z6164,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z335 4),Z3860,(R Z7198 u110 110),(R u4 Z335 4)⟩,⟨Z1137,Z5011,(R Z7817 u64 64),Z1137⟩,⟨Z1935,(R (R Z5485 u91 91) u124 124),Z1935,Z1935⟩,⟨(R u53 Z2819 53),Z6471,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4196 u91 91),Z7399,(R u4 Z548 4)⟩,⟨Z1326,(R Z5110 u86 86),Z1326,Z1326⟩,⟨(R u121 Z2121 121),(R Z5683 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),Z6746,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z713,Z4536,Z7512,Z713⟩,⟨(R u78 Z1532 78),(R Z5221 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z5836 u124 124),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3352,(R Z6916 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,(R Z6958 u64 64),(R u1 Z13 1)⟩,⟨Z743,Z4620,Z7576,Z743⟩,⟨Z1568,Z5266,Z1568,Z1568⟩,⟨(R u48 (R u47 Z2463 47) 48),Z5962,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3645,(R Z7106 u64 64),(R u1 Z180 1)⟩,⟨(R u4 Z986 4),Z4938,Z7703,(R u4 Z986 4)⟩,⟨Z1814,(R Z5393 u120 120),Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z6294,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z384,(R Z4051 u86 86),Z7246,Z384⟩,⟨Z1179,(R Z5052 u120 120),Z1179,Z1179⟩,⟨Z1977,Z5527,Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R Z6531 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,Z4291,Z7432,Z599⟩,⟨(R u32 Z1399 32),(R Z5146 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 Z2194 47),(R Z5728 u120 120),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6806,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z6995,(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4682 u124 124),(R Z7626 u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1608 32),(R Z5304 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,Z6030,Z2582,Z2582⟩⟩,⟨⟨Z228,Z3778,(R Z7141 u110 110),Z228⟩,⟨(R u53 Z1027 53),(R (R Z4963 u91 91) u124 124),(R Z7732 u64 64),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5420 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6362,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4110 u124 124),(R Z7286 u64 64),(R u65 Z431 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5071 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2026,Z5560,Z2026,Z2026⟩,⟨(R u121 Z2936 121),(R Z6614 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z637,(R (R Z4359 u91 91) u124 124),Z7459,Z637⟩,⟨Z1470,(R (R Z5179 u86 86) u120 120),Z1470,Z1470⟩,⟨(R Z2240 u111 111),(R Z5792 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u47 Z3230 47),Z6846,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3563,Z7037,(R u4 (R u1 Z92 1) 4)⟩,⟨Z887,(R Z4714 u120 120),Z7654,Z887⟩,⟨(R u1 Z1668 1),(R Z5326 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2644,(R Z6098 u64 64),Z2644,Z2644⟩⟩,⟨⟨Z307,Z3828,Z7176,Z307⟩,⟨Z1093,Z4997,Z7782,Z1093⟩,⟨(R u117 Z1905 117),(R (R Z5461 u91 91) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6425,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z512,(R Z4166 u86 86),(R Z7342 u64 64),Z512⟩,⟨Z1288,(R (R Z5091 u86 86) u91 91),Z1288,Z1288⟩,⟨(R Z2078 u112 112),(R Z5583 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2955 57),(R (R Z6698 u64 64) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4484,Z7481,(R (R u78 Z701 78) u110 110)⟩,⟨Z1499,Z5200,Z1499,Z1499⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5824 u120 120),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z6889,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3608,Z7073,(R u68 Z161 68)⟩,⟨Z940,(R Z4913 u86 86),(R Z7677 u64 64),Z940⟩,⟨(R u106 Z1752 106),Z5361,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2677,Z6182,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z345 4),Z3866,Z7213,(R u4 Z345 4)⟩,⟨Z1153,(R Z5025 u120 120),(R Z7822 u64 64),Z1153⟩,⟨Z1945,(R (R Z5496 u91 91) u124 124),Z1945,Z1945⟩,⟨(R u117 Z2843 117),(R Z6490 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,Z7405,(R u4 Z557 4)⟩,⟨Z1336,(R Z5114 u86 86),Z1336,Z1336⟩,⟨(R u121 Z2128 121),(R Z5695 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z6757,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z717,(R Z4543 u124 124),(R Z7518 u110 110),Z717⟩,⟨(R (R Z1548 u86 86) u96 96),Z5227,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z5856,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,(R Z6970 u64 64),(R u1 Z18 1)⟩,⟨(R Z754 u111 111),(R Z4634 u120 120),(R Z7584 u110 110),(R Z754 u111 111)⟩,⟨Z1572,(R Z5282 u124 124),Z1572,Z1572⟩,⟨(R u48 Z2472 48),Z5978,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3672,Z7112,(R u1 Z192 1)⟩,⟨(R u68 Z999 68),Z4946,(R Z7711 u64 64),(R u68 Z999 68)⟩,⟨Z1818,(R Z5404 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6310,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4061 u91 91),(R Z7256 u64 64),(R u1 Z396 1)⟩,⟨(R u32 Z1184 32),Z5056,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u47 Z1992 47),Z5534,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u57 Z2920 57),Z6542,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4304 u124 124),Z7438,(R Z621 u14 14)⟩,⟨Z1410,(R Z5160 u86 86),Z1410,Z1410⟩,⟨(R u47 Z2202 47),(R Z5740 u124 124),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R Z3180 u64 64),Z6819,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R Z7008 u64 64),Z35⟩,⟨(R u65 Z840 65),Z4688,Z7634,(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),(R Z5311 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,Z6046,Z2602,Z2602⟩⟩,⟨⟨(R Z253 u14 14),Z3787,Z7153,(R Z253 u14 14)⟩,⟨(R u53 Z1038 53),Z4970,Z7742,(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z5426 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6377,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4120,Z7295,(R (R Z462 u14 14) u42 42)⟩,⟨Z1235,(R Z5076 u86 86),Z1235,Z1235⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z6638 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z651,Z4374,Z7466,Z651⟩,⟨Z1474,(R (R Z5183 u86 86) u120 120),Z1474,Z1474⟩,⟨(R Z2266 u42 42),(R Z5803 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3244,(R Z6862 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,Z7047,(R u68 (R u65 Z118 65) 68)⟩,⟨Z892,(R Z4722 u124 124),(R Z7659 u64 64),Z892⟩,⟨(R u65 Z1700 65),Z5334,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6118,Z2658,Z2658⟩⟩,⟨⟨Z321,Z3833,Z7186,Z321⟩,⟨Z1100,Z5001,(R Z7790 u64 64),Z1100⟩,⟨(R u117 Z1913 117),(R Z5475 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6442,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z518,(R (R Z4176 u86 86) u120 120),Z7356,Z518⟩,⟨Z1305,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1305,Z1305⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5660 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6725,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z705,(R Z4502 u124 124),(R Z7488 u64 64),Z705⟩,⟨(R u32 Z1504 32),Z5207,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u48 Z2351 48),(R Z5828 u120 120),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3615,(R Z7078 u110 110),(R u68 Z165 68)⟩,⟨(R Z964 u91 91),(R (R Z4918 u86 86) u124 124),(R Z7683 u110 110),(R Z964 u91 91)⟩,⟨Z1782,Z5368,Z1782,Z1782⟩,⟨Z2683,Z6214,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R Z7226 u64 64),(R u4 Z352 4)⟩,⟨Z1160,(R Z5032 u120 120),(R (R Z7829 u64 64) u110 110),Z1160⟩,⟨Z1954,(R (R Z5500 u91 91) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2847 117),Z6506,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4238 u120 120),Z7411,(R u4 Z564 4)⟩,⟨Z1340,(R Z5132 u86 86),Z1340,Z1340⟩,⟨(R u106 Z2176 106),(R (R Z5702 u120 120) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3072,Z6767,Z3072,Z3072⟩⟩,⟨⟨(R u47 Z721 47),Z4590,(R Z7530 u64 64),(R u47 Z721 47)⟩,⟨(R u32 Z1556 32),(R Z5232 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2415 47),(R (R Z5863 u120 120) u124 124),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3376,Z6933,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,Z6977,(R u65 Z23 65)⟩,⟨Z758,Z4642,(R Z7596 u64 64),Z758⟩,⟨Z1595,(R Z5289 u124 124),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5994,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R Z7117 u64 64),(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),(R Z4952 u91 91),(R Z7719 u110 110),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5409 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6326,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4086,Z7266,(R u65 Z415 65)⟩,⟨(R u32 Z1191 32),(R Z5061 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2007,(R Z5539 u124 124),Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z6566 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4312,(R Z7443 u64 64),(R u78 Z627 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5164 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨Z3197,(R Z6825 u110 110),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3528,(R Z7023 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),(R Z4698 u124 124),(R Z7639 u110 110),(R u65 Z851 65)⟩,⟨(R u32 Z1623 32),(R Z5316 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,Z6062,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z269 78),Z3801,Z7161,(R u78 Z269 78)⟩,⟨(R u117 Z1067 117),(R Z4975 u120 120),(R Z7753 u64 64),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5430 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z6398 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4134 u86 86),(R Z7306 u64 64),(R u106 Z470 106)⟩,⟨(R u57 Z1253 57),(R Z5082 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2044 48),Z5575,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2944 121),Z6666,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4406 u120 120),(R Z7470 u110 110),(R u78 Z683 78)⟩,⟨Z1479,(R (R (R Z5187 u86 86) u120 120) u124 124),Z1479,Z1479⟩,⟨Z2295,(R Z5808 u124 124),Z2295,Z2295⟩,⟨(R Z3260 u111 111),(R Z6873 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3577,(R Z7052 u64 64),(R u4 Z147 4)⟩,⟨(R Z911 u86 86),Z4732,Z7665,(R Z911 u86 86)⟩,⟨(R Z1736 u42 42),Z5338,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,Z6142,Z2663,Z2663⟩⟩,⟨⟨Z328,Z3841,Z7193,Z328⟩,⟨Z1130,Z5007,Z7806,Z1130⟩,⟨Z1924,(R Z5479 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6454,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4186 u86 86),Z7383,(R Z543 u91 91)⟩,⟨Z1315,(R Z5104 u86 86),Z1315,Z1315⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5676 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3000 57),Z6734,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4512,Z7505,(R u47 Z709 47)⟩,⟨(R u32 Z1511 32),(R Z5216 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 (R u47 Z2403 47) 48),(R (R Z5832 u120 120) u124 124),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3620,Z7089,(R u68 Z169 68)⟩,⟨(R Z969 u91 91),(R Z4922 u91 91),Z7691,(R Z969 u91 91)⟩,⟨Z1790,Z5382,Z1790,Z1790⟩,⟨Z2696,Z6242,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z366 68),Z3880,Z7233,(R u68 Z366 68)⟩,⟨Z1165,Z5042,(R Z7836 u64 64),Z1165⟩,⟨Z1966,(R (R Z5504 u91 91) u120 120),Z1966,Z1966⟩,⟨Z2872,Z6514,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z580 68),Z4250,Z7423,(R u68 Z580 68)⟩,⟨Z1358,(R Z5136 u86 86),Z1358,Z1358⟩,⟨(R (R u106 Z2183 106) u110 110),Z5717,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3077 u64 64),Z6784,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u47 Z725 47),Z4604,(R Z7556 u64 64),(R u47 Z725 47)⟩,⟨(R u32 Z1560 32),Z5249,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2419 47),(R Z5867 u124 124),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,Z6947,(R u1 Z10 1)⟩,⟨Z737,Z4614,Z7568,Z737⟩,⟨Z1565,Z5263,Z1565,Z1565⟩,⟨(R u48 (R u47 Z2458 47) 48),Z5947,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3641,Z7101,(R u68 Z174 68)⟩,⟨(R u4 Z980 4),(R Z4933 u120 120),Z7699,(R u4 Z980 4)⟩,⟨Z1805,Z5389,Z1805,Z1805⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6278 u110 110),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3886,Z7242,(R u68 Z377 68)⟩,⟨Z1176,(R Z5048 u124 124),(R (R Z7845 u64 64) u110 110),Z1176⟩,⟨(R Z1974 u110 110),Z5521,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2883 u64 64),Z6528,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4270,Z7428,(R u68 Z589 68)⟩,⟨Z1394,(R Z5143 u86 86),Z1394,Z1394⟩,⟨(R (R u106 Z2188 106) u110 110),Z5723,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6798,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z6988 u110 110),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4676,(R Z7619 u110 110),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1603 u96 96),(R Z5300 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2576,(R Z6014 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z218 65),Z3756,Z7131,(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),(R Z4960 u91 91),(R Z7726 u64 64),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5415 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z6348 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4102,Z7281,(R u65 Z427 65)⟩,⟨Z1205,(R Z5068 u86 86),Z1205,Z1205⟩,⟨Z2022,(R Z5555 u120 120),Z2022,Z2022⟩,⟨(R u121 Z2933 121),Z6594,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4346 u91 91),Z7455,(R u78 Z633 78)⟩,⟨Z1450,(R Z5170 u86 86),Z1450,Z1450⟩,⟨(R Z2237 u111 111),(R Z5751 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3208 u110 110),Z6837,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,(R Z7032 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z879,Z4708,(R Z7648 u110 110),Z879⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5323 u91 91) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2634,Z6082,Z2634,Z2634⟩⟩,⟨⟨Z303,Z3823,(R (R Z7169 u64 64) u110 110),Z303⟩,⟨Z1087,Z4993,(R Z7764 u110 110),Z1087⟩,⟨(R u53 Z1887 53),(R Z5456 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),Z6414,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4157 u86 86),Z7335,(R u106 Z482 106)⟩,⟨(R u121 Z1279 121),(R Z5087 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z5580,Z2057,Z2057⟩,⟨(R u57 Z2950 57),(R Z6686 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4420,Z7477,(R u78 Z692 78)⟩,⟨Z1496,(R Z5192 u86 86),Z1496,Z1496⟩,⟨Z2320,(R Z5814 u124 124),Z2320,Z2320⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6883 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,Z7068,(R u4 Z157 4)⟩,⟨Z917,(R Z4909 u86 86),Z7673,Z917⟩,⟨(R u106 Z1746 106),Z5357,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2671,Z6170,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z339 4),Z3861,Z7200,(R u4 Z339 4)⟩,⟨Z1143,Z5021,Z7818,Z1143⟩,⟨Z1937,(R Z5487 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z6474,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4198,Z7400,(R u4 Z551 4)⟩,⟨Z1328,(R (R Z5111 u86 86) u120 120),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z5686,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R Z6747 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4538 u120 120),Z7513,(R u47 Z714 47)⟩,⟨Z1533,Z5223,Z1533,Z1533⟩,⟨(R u48 (R u47 Z2408 47) 48),Z5837,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3353,Z6917,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z6961,(R u1 Z14 1)⟩,⟨Z745,Z4626,(R Z7577 u64 64),Z745⟩,⟨Z1569,Z5277,Z1569,Z1569⟩,⟨(R u48 Z2465 48),Z5966,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3647,Z7107,(R u1 Z181 1)⟩,⟨(R u4 Z987 4),Z4940,(R Z7704 u64 64),(R u4 Z987 4)⟩,⟨Z1815,(R Z5394 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2723 53),Z6298,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z4054,(R Z7247 u64 64),Z387⟩,⟨Z1180,(R Z5053 u120 120),Z1180,Z1180⟩,⟨(R u47 Z1982 47),(R Z5528 u120 120),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2916 57),(R Z6532 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z615,(R Z4298 u120 120),(R Z7433 u64 64),Z615⟩,⟨(R u32 Z1400 32),(R Z5147 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 Z2196 47),(R Z5729 u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6812,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z6999,(R u65 Z32 65)⟩,⟨Z811,(R Z4683 u124 124),(R (R Z7629 u64 64) u110 110),Z811⟩,⟨(R u32 Z1609 32),(R (R Z5307 u120 120) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2585,Z6034,Z2585,Z2585⟩⟩,⟨⟨(R Z249 u14 14),Z3780,Z7143,(R Z249 u14 14)⟩,⟨(R u53 Z1030 53),(R Z4964 u91 91),Z7735,(R u53 Z1030 53)⟩,⟨(R u68 Z1854 68),(R Z5422 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6366,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z436,Z4113,(R Z7288 u110 110),Z436⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5072 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2027 u111 111),Z5561,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2937 121),(R Z6626 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z639,(R Z4362 u91 91),(R Z7460 u64 64),Z639⟩,⟨Z1471,(R (R Z5180 u86 86) u124 124),Z1471,Z1471⟩,⟨(R Z2241 u111 111),(R Z5793 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u47 Z3231 47),(R Z6847 u64 64),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3564,Z7038,(R u68 (R u65 Z115 65) 68)⟩,⟨Z888,(R Z4716 u120 120),Z7655,Z888⟩,⟨(R u65 Z1689 65),Z5329,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6100 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z315,Z3829,Z7179,Z315⟩,⟨Z1095,(R Z4998 u120 120),(R Z7783 u110 110),Z1095⟩,⟨(R u117 Z1907 117),(R Z5462 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z6426,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z514,(R Z4168 u86 86),Z7347,Z514⟩,⟨Z1299,(R (R Z5093 u86 86) u91 91),Z1299,Z1299⟩,⟨(R Z2079 u120 120),(R Z5585 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2977 121),(R Z6710 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4490,(R Z7482 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1500,Z5202,Z1500,Z1500⟩,⟨(R Z2346 u110 110),(R Z5825 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3609,Z7074,(R u68 Z162 68)⟩,⟨Z941,(R Z4915 u86 86),(R Z7678 u110 110),Z941⟩,⟨(R u106 Z1755 106),Z5362,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2678,Z6194,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3868,Z7218,(R u4 Z346 4)⟩,⟨Z1155,(R Z5026 u124 124),Z7825,Z1155⟩,⟨Z1947,(R Z5497 u91 91),Z1947,Z1947⟩,⟨(R u117 Z2844 117),(R Z6492 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4222,(R Z7407 u110 110),(R u4 Z560 4)⟩,⟨Z1337,(R Z5127 u86 86),Z1337,Z1337⟩,⟨(R u106 Z2164 106),Z5697,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),Z6758,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4544 u124 124),Z7520,(R u47 Z718 47)⟩,⟨Z1553,Z5229,Z1553,Z1553⟩,⟨(R u47 Z2412 47),(R Z5859 u120 120),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3372,Z6925,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z6971,(R u65 Z20 65)⟩,⟨(R Z755 u111 111),(R Z4636 u120 120),Z7586,(R Z755 u111 111)⟩,⟨Z1579,Z5283,Z1579,Z1579⟩,⟨Z2507,Z5982,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z193 1),Z3674,Z7113,(R u1 Z193 1)⟩,⟨(R u68 Z1002 68),(R Z4948 u120 120),Z7713,(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5405 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6314,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4062 u91 91),Z7259,(R u1 Z398 1)⟩,⟨Z1186,(R Z5057 u86 86),Z1186,Z1186⟩,⟨(R u47 Z1995 47),Z5536,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2922 57),Z6546,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z622 u14 14),Z4306,Z7439,(R Z622 u14 14)⟩,⟨Z1418,(R (R Z5161 u86 86) u120 120),Z1418,Z1418⟩,⟨(R u47 Z2207 47),Z5741,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R Z3181 u64 64),Z6821,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,(R Z7015 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),Z4690,Z7635,(R u65 Z843 65)⟩,⟨(R u32 Z1617 32),Z5312,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2607,Z6050,Z2607,Z2607⟩⟩,⟨⟨(R Z254 u14 14),Z3789,Z7156,(R Z254 u14 14)⟩,⟨(R u117 Z1062 117),Z4971,Z7746,(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),Z6378,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4122 u86 86),Z7298,(R Z464 u42 42)⟩,⟨(R u57 Z1239 57),(R Z5077 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2032 48),Z5565,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2941 121),Z6646,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4378,(R Z7467 u64 64),(R u78 Z679 78)⟩,⟨Z1475,(R (R Z5184 u86 86) u124 124),Z1475,Z1475⟩,⟨(R u106 Z2270 106),(R Z5804 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3246,Z6867,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3572,Z7048,(R u4 Z144 4)⟩,⟨Z894,(R Z4726 u124 124),Z7660,Z894⟩,⟨Z1706,Z5335,Z1706,Z1706⟩,⟨Z2659,Z6126,Z2659,Z2659⟩⟩,⟨⟨Z322,Z3835,(R Z7187 u64 64),Z322⟩,⟨Z1101,Z5003,(R Z7792 u110 110),Z1101⟩,⟨(R u117 Z1914 117),(R Z5476 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z6448 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z532,(R (R Z4178 u86 86) u124 124),(R Z7361 u64 64),Z532⟩,⟨Z1308,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1308,Z1308⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R u121 Z2981 121),Z6729,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4506,Z7490,Z706⟩,⟨Z1505,(R Z5208 u91 91),Z1505,Z1505⟩,⟨Z2356,(R Z5829 u124 124),Z2356,Z2356⟩,⟨Z3325,Z6902,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3616,Z7080,(R u68 Z166 68)⟩,⟨Z966,(R Z4919 u86 86),(R (R Z7684 u64 64) u110 110),Z966⟩,⟨Z1787,(R Z5369 u120 120),Z1787,Z1787⟩,⟨Z2684,(R Z6218 u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z353 4),Z3876,Z7227,(R u4 Z353 4)⟩,⟨Z1161,(R Z5033 u124 124),(R Z7832 u64 64),Z1161⟩,⟨Z1957,(R Z5501 u91 91),Z1957,Z1957⟩,⟨(R u117 Z2848 117),Z6509,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4240 u120 120),Z7417,(R u4 Z566 4)⟩,⟨Z1346,(R Z5133 u86 86),Z1346,Z1346⟩,⟨(R u106 Z2177 106),(R Z5704 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3073 u64 64),Z6779,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z722,Z4592,Z7533,Z722⟩,⟨(R u32 Z1557 32),Z5233,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2416 47),(R Z5864 u120 120),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3378,Z6934,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,(R Z6978 u110 110),(R u65 Z24 65)⟩,⟨(R u32 Z766 32),Z4644,Z7599,(R u32 Z766 32)⟩,⟨Z1599,Z5290,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5998,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3689,Z7122,(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z4954 u91 91),Z7721,(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5411,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6330,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4090,Z7272,(R u65 Z418 65)⟩,⟨(R u32 Z1197 32),(R Z5062 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2009,Z5540,Z2009,Z2009⟩,⟨(R u57 Z2929 57),Z6574,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4314 u91 91),Z7444,(R u78 Z628 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5166 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2225,Z5746,Z2225,Z2225⟩,⟨Z3199,Z6827,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,Z7025,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),(R Z4699 u124 124),Z7641,(R u65 Z854 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5318 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2611,Z6066,Z2611,Z2611⟩⟩,⟨⟨(R Z277 u86 86),Z3803,(R Z7162 u64 64),(R Z277 u86 86)⟩,⟨(R u117 Z1069 117),(R Z4976 u124 124),(R Z7755 u110 110),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5445 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z6400 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4142 u86 86),Z7318,(R u78 Z472 78)⟩,⟨(R u57 Z1254 57),(R Z5083 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2046,Z5576,Z2046,Z2046⟩,⟨(R u121 Z2945 121),(R Z6669 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4410 u124 124),Z7472,(R u78 Z684 78)⟩,⟨Z1484,(R (R Z5188 u86 86) u120 120),Z1484,Z1484⟩,⟨(R u47 Z2299 47),Z5809,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3261 u111 111),Z6876,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3579,Z7053,(R u4 Z152 4)⟩,⟨(R Z913 u86 86),(R Z4904 u86 86),(R Z7666 u64 64),(R Z913 u86 86)⟩,⟨(R Z1738 u42 42),Z5339,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,Z6146,Z2665,Z2665⟩⟩,⟨⟨Z329,Z3854,Z7195,Z329⟩,⟨Z1132,(R Z5008 u120 120),(R Z7807 u64 64),Z1132⟩,⟨Z1928,(R Z5482 u91 91),Z1928,Z1928⟩,⟨(R u53 Z2810 53),Z6458,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4188 u86 86),Z7386,(R Z544 u91 91)⟩,⟨Z1319,(R Z5106 u86 86),Z1319,Z1319⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5677 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3001 57),Z6736,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z710,Z4520,Z7506,Z710⟩,⟨(R u32 Z1513 32),(R Z5217 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z5833 u120 120),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3339,Z6908,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3633,Z7090,(R u68 Z170 68)⟩,⟨Z970,Z4923,(R Z7693 u110 110),Z970⟩,⟨Z1796,Z5384,Z1796,Z1796⟩,⟨(R (R Z2713 u120 120) u124 124),Z6258,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R Z7234 u110 110),(R u68 Z367 68)⟩,⟨Z1166,(R Z5043 u120 120),(R Z7838 u110 110),Z1166⟩,⟨Z1969,(R (R Z5505 u91 91) u120 120),Z1969,Z1969⟩,⟨Z2875,(R Z6517 u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z581 68),Z4252,Z7424,(R u68 Z581 68)⟩,⟨Z1363,(R Z5137 u86 86),Z1363,Z1363⟩,⟨(R (R u106 Z2184 106) u110 110),Z5719,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3078 u64 64),Z6787,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z732,(R Z4606 u120 120),(R Z7562 u110 110),Z732⟩,⟨(R u32 Z1561 32),(R Z5254 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2421 47),Z5868,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3386,Z6941,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37346 ok37346)
