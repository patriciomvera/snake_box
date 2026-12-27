import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27495 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 837769595174993974) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 981896874993287244) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 7010429357724455305228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 792718200839471130) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 1144039658134208519) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9371981942711529554020) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 6124985643284297842702) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 7010591500505180471332) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 1144013269854748718) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 1022431474689376278) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761947) (lf 6124994653782087483412) (lf 761947) (lf 761947)) (node (lf 3522863) (lf 1044956066809086012) (lf 3522863) (lf 3522863))) (node (node (lf 4228079631) (lf 837769594302578742) (lf 4228079631) (lf 4228079631)) (node (lf 15503794375) (lf 124806918275128) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976714764496) (lf 6789095455934860443670) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539303))) (node (node (node (lf 172037) (lf 102263642062906) (lf 172037) (lf 172037)) (node (lf 90671650296583557193433100) (lf 1026932873280389196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396644407632368042000) (lf 7010456379322219577356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906709713) (lf 7674701303260138422298) (lf 15906709713) (lf 15906709713))) (node (node (lf 2214731789) (lf 6715425585324827770924) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319140) (lf 1022435872064864268) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 8191029986742780477454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121032761) (lf 855775192826740774) (lf 8121032761) (lf 8121032761))) (node (node (lf 14564139161) (lf 963882476215304238) (lf 14564139161) (lf 14564139161)) (node (lf 499765) (lf 1022431474957811738) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 6051252713483388846100) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 2617548835) (lf 1144014369366638646) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 124809334456380) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076771388835266596) (lf 6789149499130388987926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3416479))) (node (node (node (lf 335889) (lf 123154362794068) (lf 335889) (lf 335889)) (node (lf 1062944631225090188) (lf 1035951066443415636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 8191093036038052151308) (lf 15101206673) (lf 15101206673)) (node (lf 2056437) (lf 6789149504627947126816) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 837764096744439852) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1022435872199081998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687640) (lf 7674566188674247294990) (lf 123159866687640) (lf 123159866687640)) (node (lf 140204511576254) (lf 8117423173124600873008) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1812111373) (lf 1144039658134208558) (lf 1812111373) (lf 1812111373)) (node (lf 140200551866551) (lf 1022435873407041568) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587355) (lf 7969741118750436147220) (lf 17114587355) (lf 17114587355)) (lf 3211601)) (node (node (lf 8412490009117514285188) (lf 1035927977907241014) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698520779) (lf 1022431477910601798) (lf 14698520779) (lf 14698520779)) (node (lf 1108013067185963206) (lf 990874387568099350) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 1008900883591462956))) (node (node (node (lf 1646745) (lf 119855693889626) (lf 1646745) (lf 1646745)) (node (lf 1450157) (lf 9371972927815693402198) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400632900) (lf 990868890009960460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 7305766425083811184672) (lf 991349) (lf 991349))) (node (node (lf 810731505810817156) (lf 8412697176895033917484) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 1022435872601735188) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 8191183109130111352846) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 891817184522125372) (lf 3162391) (lf 3162391))) (node (node (lf 10478164998020239933460) (lf 98964100251700) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 14161600707) (lf 124805710315558) (lf 14161600707) (lf 14161600707)) (node (lf 6510321697) (lf 1044916484390223892) (lf 6510321697) (lf 6510321697)) (lf 3391835)) (node (node (lf 3288670245) (lf 963872582892437562) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 5460875833932270125068) (lf 121510062301387) (lf 121510062301387)) (node (lf 909387) (lf 7010483408616565243930) (lf 909387) (lf 909387)) (lf 123154362794030)))) (node (node (node (node (lf 1335429) (lf 1008906381015384118) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 112158239785036) (lf 11611234467) (lf 11611234467)) (node (lf 14027415695) (lf 5682272791614206427148) (lf 14027415695) (lf 14027415695)) (node (lf 893005) (lf 828746997858500634) (lf 893005) (lf 893005))) (node (node (lf 774698310208405636) (lf 1144040758115811430) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 1022398488668962828) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 7969660050658608447502) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 936838887815741476) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 1008906378532012078) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 1130525562327777302) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 7674521155976508391444) (lf 6510321741) (lf 6510321741)) (node (lf 3473717) (lf 8117459209618201296958) (lf 3473717) (lf 3473717))) (node (node (lf 6375530511) (lf 8043699250522946633782) (lf 6375530511) (lf 6375530511)) (node (lf 127008023044291) (lf 1022435875017654328) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 7969687076654419230742) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359091))) (node (node (node (lf 1220741) (lf 1026932871938015239) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307602444) (lf 1144026463994839116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712333) (lf 6493974566855176880140) (lf 1712333) (lf 1712333)) (node (lf 15839592656) (lf 8117450182627737239578) (lf 15839592656) (lf 15839592656))) (node (node (lf 5436088337) (lf 810742498980167724) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296204436) (lf 1022398488803180558) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882133) (lf 6493947546356924235790) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 999890383050080294) (lf 2089211) (lf 2089211))) (node (node (lf 6107389979) (lf 119852807913518) (lf 6107389979) (lf 6107389979)) (node (lf 4228341815) (lf 1130525562596212762) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 720657308266528788) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 11476983971) (lf 9371909859828724056118) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1022424880303865918) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229124) (lf 8117315072439892623382) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539325))) (node (node (node (lf 1187975) (lf 8926462036) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 1144039658134208596) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 7010555458514021908492) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 8191147090228696973344) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 963864884029325356) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1022399588717477908) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 8560009904213916385294) (lf 1794139) (lf 1794139)) (node (lf 991329) (lf 999900278654730296) (lf 991329) (lf 991329))) (node (node (lf 6241345549) (lf 8264961099116549947444) (lf 6241345549) (lf 6241345549)) (node (lf 12819243169) (lf 1044959918857977888) (lf 12819243169) (lf 12819243169)) (node (lf 6510338141) (lf 8117360107336654782484) (lf 6510338141) (lf 6510338141)) (lf 3424597)) (node (node (lf 1368103) (lf 7896125300132025040954) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1044959921408114758) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 8117423158830949711894) (lf 1908841) (lf 1908841)) (lf 94566053412871))) (node (node (node (lf 10403029131) (lf 1026943869403299936) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9371954915616207143002) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8117423153333391573004) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 8117504229121800667168) (lf 958565) (lf 958565))) (node (node (lf 98966248267908) (lf 1008900882584829996) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416639157) (lf 1022439171136667668) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 999877188910546958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 999903577189630012) (lf 3522845) (lf 3522845))) (node (node (lf 2214813711) (lf 981883682867068980) (lf 2214813711) (lf 2214813711)) (node (lf 55531042086981) (lf 1022431475763118118) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 8191210134026410508308) (lf 6510223393) (lf 6510223393)) (lf 3539291)) (node (node (lf 7046832169) (lf 981886981401952314) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 6124958620587021942796) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 7969714100451206758426) (lf 614443) (lf 614443)) (lf 9060679726)))) (node (node (node (node (lf 1204363) (lf 100064484589622) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 8486466156383682871372) (lf 12550758539) (lf 12550758539)) (node (lf 13624729743) (lf 7010438364923710062604) (lf 13624729743) (lf 13624729743)) (node (lf 1941709) (lf 8191183115727181119514) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 139646433427463) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1022407284762116108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 5903633721598635327502) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 8117423166527531106340) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 918836583665713198) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 1022408385213284378) (lf 33539064504365) (lf 33539064504365)) (node (lf 761941) (lf 6493947549655459119124) (lf 761941) (lf 761941)) (node (lf 3473719) (lf 7674737355146901635140) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 918834387595395126) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 124807320944700) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 720658407778156566) (lf 1876195) (lf 1876195)) (lf 3506547))) (node (node (node (lf 188423) (lf 1144026464464650316) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1035945568885194836) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 7674566187574735667212) (lf 15101206673) (lf 15101206673)) (node (lf 15570960560) (lf 8191291202118238208026) (lf 15570960560) (lf 15570960560))) (node (node (lf 11879456911) (lf 8043600165833586163756) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1022407284896333838) (lf 34638441930791) (lf 34638441930791)) (node (lf 103971162662587912732344344) (lf 7674539167076483022862) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 761917) (lf 8560145025396877279270) (lf 761917) (lf 761917))) (node (node (lf 102264984453258) (lf 1008923970718318638) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 1022408385615937568) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 8117288049742616723476) (lf 123710025195735) (lf 123710025195735)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 9371927874227233570870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 990896378270679102) (lf 15638012101) (lf 15638012101)) (node (lf 9003074083391570215076) (lf 828744798835245078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441023))) (node (node (node (lf 1187973) (lf 139646433132551) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 981902374564741206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569923) (lf 7231952416195958210572) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 8191183119025716002848) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 94566053740588) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 1022408384810631188) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955624935450) (lf 747675607495917582) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3547567) (lf 8191210153817619808312) (lf 3547567) (lf 3547567))) (node (node (lf 6241394709) (lf 8264979113515059462196) (lf 6241394709) (lf 6241394709)) (node (lf 12752191648) (lf 1022421580024102948) (lf 12752191648) (lf 12752191648)) (node (lf 6510338129) (lf 7969822183543728963604) (lf 6510338129) (lf 6510338129)) (lf 3408215)) (node (node (lf 819747502366670982) (lf 963872580610719802) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 51132727140421) (lf 1044959922079203408) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257833) (lf 8191246163922941165590) (lf 15638257833) (lf 15638257833)) (lf 98964972404782))) (node (node (node (lf 11476787339) (lf 1144037459580928096) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 9371981937213971415130) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7969930265536739541004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 8191345248612301635616) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782145171) (lf 9371972904725949218860) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 1022405086409916438) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 8191210130727875624974) (lf 53332555817045) (lf 53332555817045)) (node (lf 3309863) (lf 972886377069330492) (lf 3309863) (lf 3309863))) (node (node (lf 4228128791) (lf 1026919679140855860) (lf 4228128791) (lf 4228128791)) (node (lf 8412634141899923931268) (lf 1022418282294476848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212065) (lf 8117504222524730900500) (lf 123710025212065) (lf 123710025212065)) (lf 3375461)) (node (node (lf 12416524455) (lf 1008908579166224442) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 7674485122781442850828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 8191093043734633545754) (lf 1941707) (lf 1941707)) (lf 837768495663366196)))) (node (node (node (node (lf 1597587) (lf 1008908580038639674) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 981896877006602316) (lf 33538393350181) (lf 33538393350181)) (node (lf 122059750981774) (lf 5903651734897633214476) (lf 122059750981774) (lf 122059750981774)) (node (lf 15906480301) (lf 972862187813437466) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 981879282806931500) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 124803965485068) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 7305586271203111387150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 828753594928267302) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1026922976333217838) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 124804905009178) (lf 4094124077) (lf 4094124077)) (node (lf 15034196186) (lf 7674539170375017906196) (lf 15034196186) (lf 15034196186)) (node (lf 3309881) (lf 8191345279398627213400) (lf 3309881) (lf 3309881))) (node (node (lf 6509830161) (lf 1008906378532257846) (lf 6509830161) (lf 6509830161)) (node (lf 5436416069) (lf 124808529051708) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 8191075027137100775446) (lf 1876069) (lf 1876069)) (lf 3187075))) (node (node (node (lf 1237127) (lf 117656804573268) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1035947767908483156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206733) (lf 8560009903114404757516) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 8191345245313766752282) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 9371765739143089799212) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680279) (lf 124804099702798) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509769) (lf 6125039686479826386958) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884494345342271550) (lf 855780690384879664) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214813717) (lf 1144034160575987758) (lf 2214813717) (lf 2214813717)) (node (lf 8523341871) (lf 137999447195680) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 8117306064141126238228) (lf 140202833862871) (lf 140202833862871)) (lf 3342663)) (node (node (lf 125905692598437) (lf 9371954895824997842998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 1022435875822960708) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 8191183113528157863958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 94566925844524))) (node (node (node (lf 1253521) (lf 1035945571099918422) (lf 1253521) (lf 1253521)) (node (lf 1369121227842846736) (lf 1008923972329013334) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133264076869) (lf 855760899175579660) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 972865486348320800) (lf 1859763) (lf 1859763))) (node (node (lf 5704458261) (lf 8412679162496524402732) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 1022421578950361108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 8191147080333092323342) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 8117504242315940200504) (lf 3260681) (lf 3260681))) (node (node (lf 4093812749) (lf 9371864822732938641460) (lf 4093812749) (lf 4093812749)) (node (lf 4765294659) (lf 1022438072698765348) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 936830091722719252) (lf 6510321753) (lf 6510321753)) (lf 3178841)) (node (node (lf 1035927981061849222) (lf 102262635135034) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 1022439175968505948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 8560289131788860375062) (lf 893027) (lf 893027)) (lf 8926167086))) (node (node (node (lf 7453250302387237781643) (lf 125353252028516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 1035951067651424352) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 8560280119092047478796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 7010555471708161441828) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 819754091852234798) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834534455804051498) (lf 1022418280549646358) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241869909) (lf 8191345238716696985614) (lf 6241869909) (lf 6241869909)) (node (lf 3522861) (lf 990910671452045372) (lf 3522861) (lf 3522861))) (node (node (lf 6375858209) (lf 1144013269855305780) (lf 6375858209) (lf 6375858209)) (node (lf 1630279) (lf 1022431476434206768) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 8191345242015231868948) (lf 123709890961617) (lf 123709890961617)) (lf 3506533)) (node (node (lf 15637749925) (lf 1035930176930496570) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 5903624713299868942348) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 7010510430214329516058) (lf 2056395) (lf 2056395)) (lf 98964972961844))))) (node (node (node (node (node (lf 286739) (lf 918834388467810358) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1008918473160163404) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 7231790286609372577804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893029) (lf 7010555466210603302938) (lf 893029) (lf 893029))) (node (node (lf 112709673787531) (lf 1144039658738401380) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286629) (lf 1144039658134372452) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 666610814203101198) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 7969822192339821985828) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 837769590141796398) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 1022435872735952918) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 6789077440436839301140) (lf 6510321749) (lf 6510321749)) (node (lf 3309873) (lf 7969876249829001691198) (lf 3309873) (lf 3309873))) (node (node (lf 6375563279) (lf 9371783759039157452854) (lf 6375563279) (lf 6375563279)) (node (lf 127008023060679) (lf 1022421581366280248) (lf 127008023060679) (lf 127008023060679)) (node (lf 8302034753247350751392) (lf 693636810013884438) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457387))) (node (node (node (lf 303109) (lf 1144016568860000314) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 9371972922318135263308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513254010118275088) (lf 7969687071156861091852) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 15906709681) (lf 7969849208440028119066) (lf 15906709681) (lf 15906709681))) (node (node (lf 3288473613) (lf 6862999537914772619308) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319124) (lf 1022438071088152588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 8559964868217642598414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8120901689) (lf 882796790993616934) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 112158239719470) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 1130522264061280282) (lf 499757) (lf 499757)) (node (lf 6510338139) (lf 6125039689778361270292) (lf 6510338139) (lf 6510338139)) (lf 3506491)) (node (node (lf 11208532131) (lf 8265105215404137693238) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 138003473989692) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132901) (lf 747680005542428694) (lf 130307766132901) (lf 130307766132901)) (lf 3441021))) (node (node (node (lf 598033) (lf 125353251864660) (lf 598033) (lf 598033)) (node (lf 1062946280693858444) (lf 123153356161108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 747674507984289804) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 8191102054232423186464) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 9371783753541599313964) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1022438071222370318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311374549144) (lf 7969714093854136991758) (lf 119311374549144) (lf 119311374549144)) (node (lf 1148555360443547838) (lf 855785088431390776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4093861909) (lf 1144040757645852718) (lf 4093861909) (lf 4093861909)) (node (lf 139650796044470) (lf 1022438072430329888) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114587351) (lf 792714902304587796) (lf 17114587351) (lf 17114587351)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 9371981917422762115126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 1022435875957178438) (lf 13758980235) (lf 13758980235)) (node (lf 1108013067185963174) (lf 999881586957058070) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1026915281966759980))) (node (node (node (lf 1646761) (lf 119855828107354) (lf 1646761) (lf 1646761)) (node (lf 11879686289) (lf 1035945570093285462) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 999876089398919180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131109) (lf 8117423164328507850784) (lf 8121131109) (lf 8121131109))) (node (node (lf 83572884127876) (lf 981879284820557868) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511025036863824265240) (lf 990873288526495764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 855761998687207438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 936853181466918972) (lf 3326231) (lf 3326231))) (node (node (lf 10478164998020239933452) (lf 1144013269855010868) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 8338874188302428700867) (lf 1022421580158320678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 7231979442191768993812) (lf 6510288977) (lf 6510288977)) (lf 3440987)) (node (node (lf 3825541157) (lf 9371909862027747311674) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 5534662810227242549260) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 7231844337501482516506) (lf 909355) (lf 909355)) (lf 125353251864622)))) (node (node (node (node (lf 1138823) (lf 1008906381149601846) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1144026463994544204) (lf 12550774955) (lf 12550774955)) (node (lf 14966988999) (lf 5903633720499123699724) (lf 14966988999) (lf 14966988999)) (node (lf 892973) (lf 7674674281662374150170) (lf 892973) (lf 892973))) (node (node (lf 918813498284261508) (lf 1144040758250029158) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 1022399588180606988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 8117234003248553295886) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 972867685371576356) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 1026920777309929518) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 1044959918186889238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794717) (lf 8117243013746342936596) (lf 794717) (lf 794717)) (node (lf 3359031) (lf 8117540274411494113342) (lf 3359031) (lf 3359031))) (node (node (lf 6375858199) (lf 8265060179407863906358) (lf 6375858199) (lf 6375858199)) (node (lf 15503909063) (lf 990893079735795768) (lf 15503909063) (lf 15503909063)) (node (lf 1013430876934635680) (lf 8117261029244364079126) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391859))) (node (node (node (lf 1351813) (lf 112159112495180) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 981902372551442516) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 6789122472035066576908) (lf 15101206729) (lf 15101206729)) (node (lf 15839592624) (lf 8117459189826991996954) (lf 15839592624) (lf 15839592624))) (node (node (lf 5436219409) (lf 9371756731943835041836) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1022399588314824718) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 6789095451536813932558) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 7674701309857208188966) (lf 2056411) (lf 2056411))) (node (node (lf 6107389979) (lf 123151745450030) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 1044959918455324698) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376087639) (lf 7010483405318030360596) (lf 6376087639) (lf 6376087639)) (lf 3195205)) (node (node (lf 8338730055520019054755) (lf 8265123229802647207990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1022431477373730878) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229092) (lf 8191102048734865047574) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359103))) (node (node (node (lf 1253511) (lf 9060679764) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 1144040757645852756) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 8117360102938608271372) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 828750296393383968) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 981879282807242796) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 1022401787740766228) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 6493992582353198022670) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 1044936275599523896) (lf 3416479) (lf 3416479))) (node (node (lf 6241624091) (lf 819754096281436212) (lf 6241624091) (lf 6241624091)) (node (lf 12416589985) (lf 1022408385884373028) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 828743699323617300) (lf 53332690018385) (lf 53332690018385)) (lf 3473749)) (node (node (lf 56628540203047) (lf 8265060181606887161914) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 1022435876628267088) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 8191210135125922136086) (lf 66527500755045) (lf 66527500755045)) (lf 94567060668460))) (node (node (node (lf 11476770955) (lf 1035951068658057312) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1026940569861783642) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 8191210129628363997196) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 8191291205416773091360) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 9371954890327439704108) (lf 1237015) (lf 1237015)) (node (lf 101717107974313) (lf 1044959918052671508) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224362949183415074970) (lf 7674701296663068655630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408159) (lf 1044939574134423612) (lf 3408159) (lf 3408159))) (node (node (lf 4228128795) (lf 9371927873127721943092) (lf 4228128795) (lf 4228128795)) (node (lf 97926090784102505085681668) (lf 1022435873809694758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106389051217826615441096736) (lf 8117450179329202356244) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3318163)) (node (node (lf 7046897705) (lf 9371927876426256826426) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 6493893502061884063756) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164704931299370) (lf 8117288053041151606810) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 139646903238702)))) (node (node (node (node (lf 1335435) (lf 100064618807350) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 963882478497087564) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966907023) (lf 7969669056758351577100) (lf 14966907023) (lf 14966907023)) (node (lf 1941677) (lf 8560117997202043240474) (lf 1941677) (lf 1941677))) (node (node (lf 3154255887) (lf 139647037456504) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740197) (lf 1022408384273760268) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 6789077437138304417806) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 8191345250811324891172) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 963872580610506798) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 1022413882771505178) (lf 4094124085) (lf 4094124085)) (node (lf 761933) (lf 6789095454835348815892) (lf 761933) (lf 761933)) (node (lf 3522871) (lf 8117540284307098763344) (lf 3522871) (lf 3522871))) (node (node (lf 270361) (lf 9371864823832450269238) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 138001460478012) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 7010483406417541988374) (lf 1892579) (lf 1892579)) (lf 3252619))) (node (node (node (lf 319495) (lf 1144026463994478599) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 117655797940308) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712273) (lf 7969714092754625363980) (lf 1712273) (lf 1712273)) (node (lf 974965) (lf 8117540254620284813338) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 8264961094718503436332) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1022408384407977998) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297584173080) (lf 7969687072256372719630) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1711431637323710524) (lf 8191345251910836518950) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 119857170497674) (lf 117655797940270) (lf 119857170497674) (lf 119857170497674)) (node (lf 4228309039) (lf 1022413883174158368) (lf 4228309039) (lf 4228309039)) (node (lf 15101321435) (lf 8191075026037589147668) (lf 15101321435) (lf 15101321435)) (lf 3227975)) (node (node (lf 99517413499043) (lf 8412724203990356328502) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 1130525565012131902) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 7010591492808599076886) (lf 1892455) (lf 1892455)) (lf 3473791))) (node (node (node (lf 1253509) (lf 139647037456468) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 9371927891819419615318) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7674674273965792755724) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 855771894291857440) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1144008871808499756) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1022413882368851988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765561280206010400794) (lf 8117315068041846112270) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3383707) (lf 7674728341350577111096) (lf 3383707) (lf 3383707))) (node (node (lf 4093911053) (lf 837768494790950964) (lf 4093911053) (lf 4093911053)) (node (lf 12752126112) (lf 1022424878559035428) (lf 12752126112) (lf 12752126112)) (node (lf 53332689952801) (lf 8117396136133673811988) (lf 53332689952801) (lf 53332689952801)) (lf 3424599)) (node (node (lf 1035920284480454790) (lf 981886979388637242) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1022438076188426328) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 8191291199919214952470) (lf 15638241481) (lf 15638241481)) (lf 100064484048942))) (node (node (node (lf 13624270987) (lf 1144037459715145824) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 1144034160576233562) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 8117540246923703418892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 8560280130087163756576) (lf 7852433461) (lf 7852433461))) (node (node (lf 819738705199775878) (lf 1035922480349102124) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 1022407285433204758) (lf 12416622745) (lf 12416622745)) (node (lf 6510321755) (lf 8191237152325639897102) (lf 6510321755) (lf 6510321755)) (node (lf 3375405) (lf 999907975236206652) (lf 3375405) (lf 3375405))) (node (node (lf 6375612439) (lf 9371972909123995729972) (lf 6375612439) (lf 6375612439)) (node (lf 1026930679425286276) (lf 124806381404208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179345) (lf 8191291198819703324692) (lf 123710025179345) (lf 123710025179345)) (lf 3391845)) (node (node (lf 15637749927) (lf 9371954898024021098554) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 8117206980551277395980) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 6494001596149522546714) (lf 1941675) (lf 1941675)) (lf 98964972666932)))) (node (node (node (node (lf 1597603) (lf 1008908580172857402) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 9371927886321861476428) (lf 26941055082509) (lf 26941055082509)) (node (lf 122059750949006) (lf 6493947545257412608012) (lf 122059750949006) (lf 122059750949006)) (node (lf 8523735143) (lf 990876586591354906) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731791) (lf 1026915279751725100) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 1022424876948422668) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 7674521152677973508110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 7010591501604692099110) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14563877013) (lf 102262634922030) (lf 14563877013) (lf 14563877013)) (node (lf 499771) (lf 137999044542490) (lf 499771) (lf 499771)) (node (lf 123160135155916) (lf 7969687075554907602964) (lf 123160135155916) (lf 123160135155916)) (lf 3359035)) (node (node (lf 15100813465) (lf 1026920777310175286) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 118753900298300) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 8560009908611962896406) (lf 57731139018789) (lf 57731139018789)) (lf 3219847))) (node (node (node (lf 1368199) (lf 123151745449989) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 119854821228628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 738667308729532428) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 6789140497428692369440) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 8264979109117012951084) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 1022424877082640398) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 6789122473134578204686) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310257855) (lf 936845484885508144) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214813709) (lf 123153356161070) (lf 2214813709) (lf 2214813709)) (node (lf 12819325111) (lf 1022424878290599968) (lf 12819325111) (lf 12819325111)) (node (lf 17114603743) (lf 6789149498030877360148) (lf 17114603743) (lf 17114603743)) (lf 3440973)) (node (node (lf 125906229469349) (lf 8486529194683838267446) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107537483) (lf 1022438074846249028) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 855766396733718550) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 810742499852582956))) (node (node (node (lf 1384593) (lf 117656670634070) (lf 1384593) (lf 1384593)) (node (lf 1369121227708629008) (lf 9371954913417183887446) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 51133264076821) (lf 882782497342455820) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 990879885126238240) (lf 1728691) (lf 1728691))) (node (node (lf 5704687637) (lf 963864886311043116) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 1022424877485293588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 828740400788733966) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 8117540271112959230008) (lf 3293449) (lf 3293449))) (node (node (lf 6241296397) (lf 981883680853753908) (lf 6241296397) (lf 6241296397)) (node (lf 13356277955) (lf 1044959919126413348) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 972858889278554132) (lf 53332555800609) (lf 53332555800609)) (lf 3277145)) (node (node (lf 2751782949) (lf 1144016568389894202) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 1130525567025397852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 6493974574551758274586) (lf 893003) (lf 893003)) (lf 9060384814))) (node (node (node (lf 1155085) (lf 125353386246244) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 9371981940512506298464) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 5534689832924518449166) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 8117360116132747804708) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 837768490630152238) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 124804636573718) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869909) (lf 8560289127390813863950) (lf 6241869909) (lf 6241869909)) (node (lf 3408175) (lf 999917870841004092) (lf 3408175) (lf 3408175))) (node (node (lf 1812127759) (lf 8264979114614571089974) (lf 1812127759) (lf 1812127759)) (node (lf 12027664485213765386246) (lf 1022435874480783408) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890961569) (lf 5903651740395191353366) (lf 123709890961569) (lf 123709890961569)) (lf 3408231)) (node (node (lf 12416589993) (lf 9371981919621785370682) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 6051198665889813790732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 8117315074638915878938) (lf 2056363) (lf 2056363)) (lf 98965107179572))))) (node (node (node (node (node (lf 1138821) (lf 100064484294710) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 1026932871938080844) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 8117234002149041668108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 8117360110635189665818) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 126452763656294) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286613) (lf 1144040757646000230) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 7010429358823966933006) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 8117396144929766834212) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 100061195714606) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 1022438071759241238) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 675621311992741908) (lf 6510321749) (lf 6510321749)) (node (lf 3375413) (lf 8117450202418946539582) (lf 3375413) (lf 3375413))) (node (node (lf 6375858203) (lf 918834385179476022) (lf 6375858203) (lf 6375858203)) (node (lf 14430036163) (lf 1022424879901212728) (lf 14430036163) (lf 14430036163)) (node (lf 1013431976714764448) (lf 7010456384819777716246) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3285391))) (node (node (node (lf 565253) (lf 1144016568994218042) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651596) (lf 1035940072535146572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791027728) (lf 8117261023746805940236) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15906513073) (lf 8117423161029972967450) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957261) (lf 8043591158634331406380) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1022439170599796748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 5903651735997144842254) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 936839987327369254) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 483355) (lf 1144026463994478638) (lf 483355) (lf 483355)) (node (lf 1564735) (lf 1022438072027676698) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 6493974571253223391252) (lf 6510338135) (lf 6510338135)) (lf 3522875)) (node (node (lf 11476967587) (lf 8412679167994082541622) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 124809468690492) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 7010510428015306260502) (lf 134705812644005) (lf 134705812644005)) (lf 3473789))) (node (node (node (lf 598041) (lf 126452763508820) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 1144037459110920276) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 7010510422517748121612) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 792721499374354464) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 918828890037256236) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 1022439170734014478) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008925627905540248) (lf 8117288046444081840142) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040505) (lf 972878680487854136) (lf 1040505) (lf 1040505))) (node (node (lf 6241345557) (lf 139646433427502) (lf 6241345557) (lf 6241345557)) (node (lf 12819308721) (lf 1130524463487221792) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479638) (lf 7010555462912068419604) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3375445)) (node (node (lf 8412526040113556504708) (lf 1144014369366933558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1022438074980466758) (lf 1663171) (lf 1663171)) (node (lf 1044962122311188646) (lf 7674701301061115166742) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 1026915279751708679))) (node (node (node (lf 7379454317793767374980) (lf 1144034161046044762) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450153) (lf 1144031961552978006) (lf 1450153) (lf 1450153)) (node (lf 102762974726246480931749908) (lf 1044912086343712780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131093) (lf 8191210140623480274976) (lf 8121131093) (lf 8121131093))) (node (node (lf 810731505810817156) (lf 9371927868729675431980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 1022438071625023508) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675210) (lf 936826793187835918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 972881979022753852) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020239884300) (lf 963869284357554228) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1613893) (lf 1022424878693253158) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 7969849205141493235732) (lf 53332287299617) (lf 53332287299617)) (lf 3473755)) (node (node (lf 7046766629) (lf 8265123232001670463546) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 5903597691702104670220) (lf 121509793849541) (lf 121509793849541)) (node (lf 811083) (lf 7305631313796454940698) (lf 811083) (lf 811083)) (lf 126452897726510)))) (node (node (node (node (lf 1204359) (lf 1026920779524898870) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 8043744298613848326220) (lf 11611234443) (lf 11611234443)) (node (lf 14027382927) (lf 6789077436038792790028) (lf 14027382927) (lf 14027382927)) (node (lf 7315497005) (lf 7969822186842263846938) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 139646433427461) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1022401787203895308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 8191020979543525720078) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 990882084149493796) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 100063611633710) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 1022405086678351898) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 8191029990041315360788) (lf 6241820749) (lf 6241820749)) (node (lf 3408183) (lf 8191327250706466537534) (lf 3408183) (lf 3408183))) (node (node (lf 6375858191) (lf 8412634131997808754742) (lf 6375858191) (lf 6375858191)) (node (lf 8486466154191170060422) (lf 1022438074040942648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 8191048005539336503318) (lf 827491) (lf 827491)) (lf 3424627))) (node (node (node (lf 1613957) (lf 112159246712908) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 1008923970718318676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712329) (lf 720652910220017676) (lf 1712329) (lf 1712329)) (node (lf 129757943038128) (lf 7969930273233320935450) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 9731956877) (lf 6863008545114027376684) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930803) (lf 1130488178395004942) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526963769429) (lf 693632411967373326) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 7969849215037097885734) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868947) (lf 8053751854) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 1130531060154433562) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 7674566191972782178324) (lf 8523604059) (lf 8523604059)) (lf 3260741)) (node (node (lf 1351717) (lf 8412697182392592056374) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 972881979761164350) (lf 14027399365) (lf 14027399365)) (node (lf 8707908163813707907236) (lf 792716001816215574) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3383707))) (node (node (node (lf 1384583) (lf 139646433132549) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 139646433427540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134467) (lf 8191147079233580695564) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7231952427191074488352) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1008900880974118956) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1022405086275698708) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 738668408241160206) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3449251) (lf 7674701319752812838968) (lf 3449251) (lf 3449251))) (node (node (lf 2214764557) (lf 9371765743541136310324) (lf 2214764557) (lf 2214764557)) (node (lf 104465954111648) (lf 1022418281489170468) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338137) (lf 7010591491709087449108) (lf 6510338137) (lf 6510338137)) (lf 3490133)) (node (node (lf 88859811120682653817520134) (lf 918836586618650682) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 1022438075651555408) (lf 14698504331) (lf 14698504331)) (node (lf 15638257893) (lf 8560145016600784257046) (lf 15638257893) (lf 15638257893)) (lf 1144008872278605868))) (node (node (node (lf 13624254603) (lf 123154228772960) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 9371972930014716657754) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8117450174931155845132) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 8117540257918819696672) (lf 958517) (lf 958517))) (node (node (lf 5838921751) (lf 8486529189186280128556) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 1022401787874983958) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 7969849201842958352398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440927) (lf 972885277557686332) (lf 3440927) (lf 3440927))) (node (node (lf 6375612443) (lf 1008905280631341108) (lf 6375612443) (lf 6375612443)) (node (lf 97926681115941660810297348) (lf 1022438072832983078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212121) (lf 8117459186528457113620) (lf 123710025212121) (lf 123710025212121)) (lf 3490145)) (node (node (lf 11342766245) (lf 8412724206189379584058) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 639588116927201292) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 8191075029336124031002) (lf 1941731) (lf 1941731)) (lf 139647037456430)))) (node (node (node (node (lf 1597579) (lf 1144014369836744758) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 9371909871923351961676) (lf 1417261) (lf 1417261)) (node (lf 122059750981830) (lf 8117243009348296425484) (lf 122059750981830) (lf 122059750981830)) (node (lf 15906676941) (lf 855768595756974106) (lf 15906676941) (lf 15906676941))) (node (node (lf 79174434898054) (lf 819749693805674540) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740181) (lf 1022413881831981068) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 675618013457858574) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 792724797909237798) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 981886979388424238) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 1022418280818081818) (lf 4094124085) (lf 4094124085)) (node (lf 123709890977997) (lf 693635710502256660) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211577) (lf 8191327260602071187536) (lf 3211577) (lf 3211577))) (node (node (lf 270353) (lf 963870381587464246) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 124807723647036) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 7969714098252183502870) (lf 1859779) (lf 1859779)) (lf 3375481))) (node (node (node (lf 581639) (lf 1144026464598868044) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1144031961552699476) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 8117288045344570212364) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 8191327230915257237530) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 8412535047308448284716) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 1022413881966198798) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297584074776) (lf 8117261024846317568014) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089087) (lf 828759092486406192) (lf 2089087) (lf 2089087))) (node (node (lf 119859250946194) (lf 1008926169741606958) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216672815) (lf 1022418281220735008) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 738671706776043540) (lf 140202833862875) (lf 140202833862875)) (lf 3260743)) (node (node (lf 125906229436579) (lf 8486511180285328752694) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 1022425980218163268) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 7674674279463350894614) (lf 57731273252903) (lf 57731273252903)) (lf 3506559))) (node (node (node (lf 1384581) (lf 1008923973335646294) (lf 1384581) (lf 1384581)) (node (lf 26941189365801) (lf 8412724221582542372950) (lf 26941189365801) (lf 26941189365801)) (node (lf 981902380672499858) (lf 7969822179145682452492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 882793492458733600) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 8043744281021662281772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1022418280415428628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 792711603769704462) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 7969876246530466807864) (lf 3178761) (lf 3178761))) (node (node (lf 6241394701) (lf 9371783757939645825076) (lf 6241394701) (lf 6241394701)) (node (lf 104465954111648) (lf 1022425978070679588) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338081) (lf 855765297222090772) (lf 6510338081) (lf 6510338081)) (lf 3473751)) (node (node (lf 8486322021408760414342) (lf 1008908577555513402) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 1022439175700070488) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638241449) (lf 8191327228716233981974) (lf 15638241449) (lf 15638241449)) (lf 100064618266670))) (node (node (node (lf 11476885643) (lf 1035953267547095140) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 1026943868396666976) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 8191327223218675843084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 8560289137286418513952) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 9371981911925203976236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 833265998702641304) (lf 1022408384944848918) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321755) (lf 8191291195521168441358) (lf 6510321755) (lf 6510321755)) (node (lf 3440941) (lf 972891874627551292) (lf 3440941) (lf 3440941))) (node (node (lf 4228128783) (lf 1035926878395613236) (lf 4228128783) (lf 4228128783)) (node (lf 1026932878448541828) (lf 1022424879364341808) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179297) (lf 8117540251321749930004) (lf 123710025179297) (lf 123710025179297)) (lf 3424613)) (node (node (lf 11879653541) (lf 1026922977675739194) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 8190993956846249820172) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 6789149501329412243482) (lf 1859787) (lf 1859787)) (lf 963869285229969460)))) (node (node (node (node (lf 7158066364012550996100) (lf 1026922978548154426) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1008918474770874444) (lf 33538393350157) (lf 33538393350157)) (node (lf 122059348295822) (lf 6789095450437302304780) (lf 122059348295822) (lf 122059348295822)) (node (lf 7449927727) (lf 999883785980313626) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 94566053429292) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 1022425976460066828) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 7969669057857863204878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147497) (lf 7674674288259443916838) (lf 8121147497) (lf 8121147497))) (node (node (lf 12416458905) (lf 1144016568389681198) (lf 12416458905) (lf 12416458905)) (node (lf 4094074925) (lf 1130507970409906202) (lf 4094074925) (lf 4094074925)) (node (lf 14832845004) (lf 8117261028144852451348) (lf 14832845004) (lf 14832845004)) (lf 3391803)) (node (node (lf 15100813457) (lf 1035927976699134006) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 124809065988156) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 738672806287671318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375485))) (node (node (node (lf 1630343) (lf 123154228576340) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1144034160575987796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432081) (lf 7010501415318493364236) (lf 14027432081) (lf 14027432081)) (node (lf 13651122103079349665842) (lf 738678303845810208) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 8412553061706957799468) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 1022425976594284558) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687688) (lf 720654009731645454) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204511772894) (lf 990888681219260464) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 4093911067) (lf 1144037459110920238) (lf 4093911067) (lf 4093911067)) (node (lf 17114325179) (lf 1022425977802244128) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 747678906030800916) (lf 14967070935) (lf 14967070935)) (lf 3457357)) (node (node (lf 125906229502117) (lf 1026920778652483638) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679563) (lf 1022439174357893188) (lf 1679563) (lf 1679563)) (node (lf 135805324288199) (lf 891795194289553430) (lf 135805324288199) (lf 135805324288199)) (lf 819749699241558060))) (node (node (node (lf 1646737) (lf 117656804851798) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 8486529212276024311894) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 936825693676208140) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 999887084515196960) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 9371909854331165917228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1022425976996937748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 7010591488410552565774) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 8191345261806441168952) (lf 3195149) (lf 3195149))) (node (node (lf 6241624085) (lf 1008905279020630068) (lf 6241624085) (lf 6241624085)) (node (lf 13624713411) (lf 1022413883576811558) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 990873288056471572) (lf 6510321745) (lf 6510321745)) (lf 3293529)) (node (node (lf 3288670247) (lf 8265105217603160948794) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939107644646129676) (lf 1044959922884509788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 6789122479731647971354) (lf 892971) (lf 892971)) (lf 117656804573230))) (node (node (node (lf 5167521805) (lf 1144039658134208517) (lf 5167521805) (lf 5167521805)) (node (lf 12550824099) (lf 1144037459111116896) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 5682263785514463297550) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 8191147092427720228900) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1008905279020367918) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 1022424877619511318) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241869901) (lf 5682272796012252938260) (lf 6241869901) (lf 6241869901)) (node (lf 3440943) (lf 1044953867785797692) (lf 3440943) (lf 3440943))) (node (node (lf 4228079639) (lf 8412553067204515938358) (lf 4228079639) (lf 4228079639)) (node (lf 12027736542807803314182) (lf 1022438073504071728) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890896033) (lf 6051225692985136201750) (lf 123709890896033) (lf 123709890896033)) (lf 3424615)) (node (node (lf 15637815465) (lf 1144016568390189114) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 6789068428839538032652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 8191102050933888303130) (lf 1663147) (lf 1663147)) (lf 1144013270325116980))))) (node (node (node (node (node (lf 1204357) (lf 963870384741597238) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 1035940071327039564) (lf 3959808043) (lf 3959808043)) (node (lf 14966989003) (lf 8191020978444014092300) (lf 14966989003) (lf 14966989003)) (node (lf 7315693613) (lf 8191147086930162090010) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 126452897874022) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 1022395190134030348) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 7674512145478718750734) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 855774093315112996) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 963870381587218478) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 1022439171270885398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 7010438369321756573716) (lf 6510321741) (lf 6510321741)) (node (lf 3424565) (lf 8191237178713918963774) (lf 3424565) (lf 3424565))) (node (node (lf 4228046863) (lf 7896125297933001785398) (lf 4228046863) (lf 4228046863)) (node (lf 15503777987) (lf 1022431476971077688) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976714698912) (lf 7674539171474529533974) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3482023))) (node (node (node (lf 1155205) (lf 112159246417996) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 9371981929517390020684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206733) (lf 8191048000041778364428) (lf 15101206733) (lf 15101206733)) (node (lf 15638077617) (lf 8191210137324945391642) (lf 15638077617) (lf 15638077617))) (node (node (lf 3288604689) (lf 8264952087519248678956) (lf 3288604689) (lf 3288604689)) (node (lf 1098977826827436180) (lf 1044959917515800588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 6125012664882062114830) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643491687329514818043960) (lf 990883183661121574) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 745499) (lf 117653516222510) (lf 745499) (lf 745499)) (node (lf 34638576148527) (lf 1130524463084568602) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620447) (lf 6789122476433113088020) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 12013838499) (lf 963870383869182006) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 127558583386172) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 7674593214670058078230) (lf 128108474179749) (lf 128108474179749)) (lf 3506557))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726548) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 125352379449428) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 792710504258076684) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7010555469509138186272) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 9371864818334892130348) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1044959917650018318) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866572952) (lf 8191075022739054264334) (lf 123159866572952) (lf 123159866572952)) (node (lf 1040481) (lf 990893079265771576) (lf 1040481) (lf 1040481))) (node (node (lf 4093861901) (lf 819754093865517108) (lf 4093861901) (lf 4093861901)) (node (lf 12819308705) (lf 1022439171941974048) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 7969786154746709934100) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 8412526040113757855876) (lf 918836584202731578) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794251) (lf 1022439174492110918) (lf 1794251) (lf 1794251)) (node (lf 1108012517094375590) (lf 7969849206241004863510) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 94566926450732))) (node (node (node (lf 9597722763) (lf 1026943869269082208) (lf 9597722763) (lf 9597722763)) (node (lf 1450129) (lf 1008926171352268890) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 7969849200743446724620) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 7969930276531855818784) (lf 8121131061) (lf 8121131061))) (node (node (lf 98966046916740) (lf 8412724198492798189612) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308765289616048152) (lf 1130524462681915412) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675162) (lf 990869989521588238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 990896377800671292) (lf 3490077) (lf 3490077))) (node (node (lf 2214813719) (lf 8265123228703135580212) (lf 2214813719) (lf 2214813719)) (node (lf 55531042054213) (lf 1022425978204897318) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 8117423157731438084116) (lf 6510288929) (lf 6510288929)) (lf 3490139)) (node (node (lf 3825606697) (lf 8486484160886587736122) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 6051171644292049518604) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 7674566195271317061658) (lf 811051) (lf 811051)) (lf 8926461998)))) (node (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 8265105227498765598796) (lf 12550758563) (lf 12550758563)) (node (lf 14966988943) (lf 675616913946230796) (lf 14966988943) (lf 14966988943)) (node (lf 1941733) (lf 8117396139432208695322) (lf 1941733) (lf 1941733))) (node (node (lf 918828891648401540) (lf 139646903238776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025196665124454420) (lf 1022405085738827788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 5682272792713718054926) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 999889283538452516) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 1144014369366392878) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1130491477735243802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 5903651739295679725588) (lf 6241820749) (lf 6241820749)) (node (lf 3424567) (lf 8191345265104976052286) (lf 3424567) (lf 3424567))) (node (node (lf 10551960982613844508694) (lf 8486421108292781178934) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1646665) (lf 1044959920468590648) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 6789122477532624715798) (lf 843875) (lf 843875)) (lf 3473779))) (node (node (node (lf 122887) (lf 1144026463994478597) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 1026938369496236116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843409) (lf 7010483400919983849484) (lf 1843409) (lf 1843409)) (node (lf 15839396016) (lf 8117504225823265783834) (lf 15839396016) (lf 15839396016))) (node (node (lf 10805715087) (lf 7527091331768779194412) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796967) (lf 1022405085873045518) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584173128) (lf 7010456380421731205134) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 958525) (lf 8117423167627042734118) (lf 958525) (lf 958525))) (node (node (lf 120409073868939) (lf 139646433132590) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705583) (lf 1022407286104293408) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 7969714097152671875092) (lf 8523604055) (lf 8523604055)) (lf 3162439)) (node (node (lf 55528894341157) (lf 981884782378696758) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 1022435875420307518) (lf 14564270277) (lf 14564270277)) (node (lf 9003056068993060733092) (lf 8191147084731138834454) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408255))) (node (node (node (lf 1646727) (lf 139646903238740) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 8265123247394833252438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 828739301277106188) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7969822190140798730272) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1026915279752036396) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1022407285298987028) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 6789149494732342476814) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3514795) (lf 8117423177522647384120) (lf 3514795) (lf 3514795))) (node (node (lf 4093911061) (lf 8043618184630142189620) (lf 4093911061) (lf 4093911061)) (node (lf 12752191664) (lf 124805576097828) (lf 12752191664) (lf 12752191664)) (node (lf 53332690018337) (lf 7231952420594004721684) (lf 53332690018337) (lf 53332690018337)) (lf 3359063)) (node (node (lf 127005875298467) (lf 9371864826031473524794) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1022439175163199568) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8191237156723686408214) (lf 15638257865) (lf 15638257865)) (lf 1144008872412823596))) (node (node (node (lf 10403045515) (lf 123154362990688) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 1035947769116541018) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 8117459182130410602508) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 8191327234213792120864) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546404981246148614) (lf 1026915281094344748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 1130488178931875862) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 8117423154432903200782) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 990899676335603772) (lf 3195173) (lf 3195173))) (node (node (lf 2214780943) (lf 9371954894725486215220) (lf 2214780943) (lf 2214780943)) (node (lf 918844288368394372) (lf 1044959919260631078) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212113) (lf 7969930269934786052116) (lf 123710025212113) (lf 123710025212113)) (lf 3514795)) (node (node (lf 11879653543) (lf 8486511182484352008250) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 7010402336126691033100) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 738675005310926874) (lf 2056429) (lf 2056429)) (lf 819754097153851444)))) (node (node (node (node (lf 1335443) (lf 1144014369970962486) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 8265123241897275113548) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766901390) (lf 8191029985643268849676) (lf 114362766901390) (lf 114362766901390)) (node (lf 15906676909) (lf 936833390257602586) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 837764092583591980) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1022418279878557708) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 7010438366023221690382) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 8117360117232259432486) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780629) (lf 1008908577555300398) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 1130504671874973722) (lf 4094124077) (lf 4094124077)) (node (lf 123160135155916) (lf 7010456383720266088468) (lf 123160135155916) (lf 123160135155916)) (node (lf 3277113) (lf 8191345275000580702288) (lf 3277113) (lf 3277113))) (node (node (lf 794657) (lf 981884780365381686) (lf 794657) (lf 794657)) (node (lf 7047028807) (lf 124807857881148) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 8117288050842128351254) (lf 1859747) (lf 1859747)) (lf 3449251))) (node (node (node (lf 1171591) (lf 117656670355540) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 1008926169741606996) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 8191075021639542636556) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 8560262112390119358490) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 819749698234925100) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 1022418280012775438) (lf 34638307680295) (lf 34638307680295)) (node (lf 103972048137830297449857048) (lf 8191048001141289992206) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523604031) (lf 8117396151526836600880) (lf 8523604031) (lf 8523604031))) (node (node (lf 119859250946186) (lf 119854821228590) (lf 119859250946186) (lf 119859250946186)) (node (lf 8523341879) (lf 124805307662368) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 7010501419716539875348) (lf 15101321431) (lf 15101321431)) (lf 3293511)) (node (node (lf 99517413531813) (lf 1008906380142968886) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 1022431477776384068) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 8117396137233185439766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539327))) (node (node (node (lf 1646725) (lf 1026938371845161046) (lf 1646725) (lf 1646725)) (node (lf 26941189365777) (lf 8486511197877514797142) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 8117396131735627300876) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 936836688792485920) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 8265105209906579554348) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 124804502355988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350227) (lf 8117360104038119899150) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 8117450199120411656248) (lf 3227913) (lf 3227913))) (node (node (lf 6241624097) (lf 918833288083767348) (lf 6241624097) (lf 6241624097)) (node (lf 12349472928) (lf 1022435873675477028) (lf 12349472928) (lf 12349472928)) (node (lf 53332555800657) (lf 882786895388966932) (lf 53332555800657) (lf 53332555800657)) (lf 3490135)) (node (node (lf 1035927981128999046) (lf 1035930175722389562) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132458639373) (lf 1044959922616074328) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 8191345243114743496726) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 102263507337262))) (node (node (node (lf 13624369291) (lf 1035953267681312868) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 9371972933313251541088) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 8191345237617185357836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443539636) (lf 747687702123823140) (lf 16443539636) (lf 16443539636))) (node (node (lf 963870386017198214) (lf 1144008871808794668) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 1022413882503069718) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 8191327224318187470862) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457325) (lf 999913472794427452) (lf 3457325) (lf 3457325))) (node (node (lf 6375612431) (lf 9371981916323250487348) (lf 6375612431) (lf 6375612431)) (node (lf 1026932878649892996) (lf 1022425978875985968) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025113761) (lf 8191327227616722354196) (lf 123710025113761) (lf 123710025113761)) (lf 3457381)) (node (node (lf 12416524453) (lf 9371972912422530613306) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 5682263784414951669772) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 747682204565684250) (lf 1859755) (lf 1859755)) (lf 1008905281503756340)))) (node (node (node (node (lf 106501) (lf 102263507845178) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 9371954907919625748556) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 693631312455745548) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1044919782925107226) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 1144008871808188460) (lf 5435957263) (lf 5435957263)) (node (lf 828761849185206420) (lf 1022431474018287628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 8117243010447808053262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121032793) (lf 8117396146029278461990) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942553) (lf 112155823800366) (lf 14563942553) (lf 14563942553)) (node (lf 4094074925) (lf 1022424877887946778) (lf 4094074925) (lf 4094074925)) (node (lf 15034196172) (lf 8191048004439824875540) (lf 15034196172) (lf 15034196172)) (lf 3440955)) (node (node (lf 123156108083344) (lf 100063611879478) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 120952923586620) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280612) (lf 8191093041535610290198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391869))) (node (node (node (lf 204817) (lf 123151745449991) (lf 204817) (lf 204817)) (node (lf 1062946280693907596) (lf 1026943867054456916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206729) (lf 7674584201973245181964) (lf 15101206729) (lf 15101206729)) (node (lf 2023669) (lf 7010501426313609642016) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 8486340038001930223660) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1022431474152505358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 7010483402019495477262) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204511772862) (lf 999895880608219184) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 6241394715) (lf 125352379449390) (lf 6241394715) (lf 6241394715)) (node (lf 17114325175) (lf 1022431475360464928) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 7010510426915794632724) (lf 140202699612375) (lf 140202699612375)) (lf 3490125)) (node (node (lf 6641602578041397330052) (lf 9371972910223507357750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980291) (lf 1044959921273897028) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 972859988790181910) (lf 128108608413863) (lf 128108608413863)) (lf 918828887084204039))) (node (node (node (lf 1384601) (lf 1144031962157006934) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 1026938370838528086) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 972854491232043020) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1044923081459990560) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 8265123224305089069100) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 1022431474555158548) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 8117396132835138928654) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 882809985133166652) (lf 3195157) (lf 3195157))) (node (node (lf 6241624077) (lf 1026919677798547508) (lf 6241624077) (lf 6241624077)) (node (lf 14161584323) (lf 1022418281623388198) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 999880487445430292) (lf 53332555735073) (lf 53332555735073)) (lf 3359067)) (node (node (lf 3825541159) (lf 8486466146488078221370) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114897932) (lf 1044959923018727518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909411) (lf 720660606801412122) (lf 909411) (lf 909411)) (lf 119855827861550))) (node (node (node (lf 5167751181) (lf 1144039658604183652) (lf 5167751181) (lf 5167751181)) (node (lf 12550824083) (lf 1035953266674679908) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 5903624714399380570126) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 828752495416639524) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 98964099989550) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 1022425977131155478) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869901) (lf 5903633724897170210836) (lf 6241869901) (lf 6241869901)) (node (lf 3457327) (lf 999920069864292412) (lf 3457327) (lf 3457327))) (node (node (lf 6375563287) (lf 8486340043499488362550) (lf 6375563287) (lf 6375563287)) (node (lf 98531217821732469624815622) (lf 1022439173015715888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 6493947550754970746902) (lf 123709622460577) (lf 123709622460577)) (lf 3457383)) (node (node (lf 15637881001) (lf 963882476215369804) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 666609714691473420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1126029664382959786) (lf 6789194537325686030362) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 1144013269854748679))))))
set_option maxRecDepth 524288 in
private def p27495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc19482f89e473d243ce47fb9f3e17fa3cfc5f50cae13aa365c0ed058506e60dc88fe88631ab413c833b061d06e6795896908621b2c3cf81b90a663eea218cf2b12d20ce430f84310f5e3f0c7ce86b88f3f3c8c7958969025e06e426d87f90f3e1fec7e9866912e2185430b8957011a22a47b4c07f064631823fdcf231e5625a4096812f0372136c27183390ff21fec7cf81b91ece3da445483231dcd3f4e30086b306463f3e30988a89f8714f40dc4f978852105a795c5011e46048c19c861f037210c4363896d1f2e1d8436587af0d721a147954f97837210c426784491e5714dc4b24f239e4625a42808f2a9f070ef41fd4f2b9e4625a42188f2b0ec21b2c3d78f829f0b0ec40324f838c3e10c43568f4d1f86252c13c83089e573e0c7954f2383721b1c7c24f1f8d5a1eac1868f2304fa09fc7d34f0f8db2011a3d5c6ad0bfa083c1088f1e83733ed44bc81b9086223fc7cb87ab06723c3a3d5c7ab0a0225a27e4c75d0e331dac38c4f978f5625a42188fc30f5e1b2c3b08961088e13e4795c127099d1d7e22484728de716fc2eb46d38da61bca25ec6110c5106e625e875f0da61e740dc88a90c1613bc1918fc90d6512f621887ab097a25a23c1c64f060d12f63c184bc8373184c10587ab12d210c435687f90f0612f43b086cb0f5e3f0c183827d04c206e411d834f03ee070a25ec4ef09791e0e3d5812712d106e610586ad1f860984183823b069e0d4c13c81b9023a0bd22f5c7830bd51eae7958fc30f561b4c3ce833b1f9e0c140978fb30ff23e5c277851512c2255c33586090d660c8c45482610c2608fc045805900b602d47db4f978ff63f3c0978f2b060a1fe40968f9f08621ab47cb832311523f4630983c70bfd3cae3fc8fb31f9e04b409784311e563ba43588f0f0a2a039c6b4814f02b23994635819d01153f3e7a286ad0ff61fe47d18fcf06193f0e19e8fc312f13f3e35685fd041e3c727d1c6ad0cb609f413f8fa309d93f36228801c9f971ab4273865b061d3f2633589609f2f3e5c77f4fc78d961e7a7e2c7ad0ebd3f0e218833b11fe252c7e0c61f1e993d16356812f079a3d147dfc6ad042204bc1864fbd80ba01840cf4fbb92da14144b04fb392da1ab47d986c70d8225e27d9c33d0d8e25e2795c3251e551db60768dca8d9f1b3c3b64f2b8d5a23fc199833912963c6c4bc44c1819603e225ecf83099d128625e8061098110c67d989790862149c4b644319f6625e42508211041e17f429086ad0ff61fe4296852f1e5625a44b2812d003a0e1420e8415086202527d9c5210d5a3eec4b4852b1f653eee25088ff0422083c2fe85210d5a1fec3fc8f1d060a04b43618f1b0d221a3c4a580f912ca25d40ec8fb981da0ccc0e58da4894312844bc85211f6b1ab419e86c089431ab47dc8fb5060d126e250864d09353ed632d852f12ca09fc13c827d0c9e14843fd87f91f6a14b4293896912da04bc00e83851ee6128c25d80f29f733ee47da43c587920f1400e4fb98a421fec296852712d225b41e3812f067610bc20c809500b2016c05880af1f6f0bd41ab45bb8b1e16ea7dac6ad1e571484296852f12d23cac4b24fb392ca3ec634886bc9f5f31ac0ac8ee89f5b07cc0f685aa9e4b164c2cb81d28ecf1d9c7928f4c9f571b3c3b34fa98f421d827d3c3cd1f453e9603b812d1f470f2c00e43bf87860efc00e4f479e8e1d827d0c01902653e7e2ca859700391cf63c3873c9f3b1a144b24f9b8c323d9a7ccc44709ee13327cbc51112c13e560f7834e8e030ce447f46d18da21c027c9c5b90dfa1df63cb877c9f23081c1264f8f8bd61d943c387829f1b098411d4f8b840e09bc1804f89822a03ca7c3c44508e13e16299896c9f07111c4b04f818ebe1eb43ce46ff8f0e1bfa0e8c03b03a13dfe17280470e2e1b663c286d8855300ac0f681a303850a7e14f864705513df601d81ef03a13dee22584e6818f0324063865c9ef309cc1834f7781e61a6407a4f7584e20b5a7b9c64f0cb61262241c5770c5d11ee23d84830cb93dc6014811900c93dbe0d181c1037e19d41514f6d834607027b5c3a5074e0fea7b4c1310d5a3d827b3c6ad041617fa7b2c3bd0bfd3d8e01d81f100c9038606280e09ec304c4099830509c617fa7afc0c502320382249c3c10bfd1236249848d0cb93d7601e83ab00c93d6e2c986a90d1e19727acc08901163d5e30c823a8113009c04446ef8f361bba7aac1ed0076068c0ea4f53807607bc0eb472f8f321cba21ac43500c93d4638d87230da61b3c3ce8767099e134431a85db0d653d3e0d7831d0a1d3d3634383370d713cce1da80648bb31764359879d0da61c6c3c482f90bce18f22ecc5d90bba18f417c873b8f1a1e5c38f46f58186039a366c6ab0a663cca287c50f06d219bc03f858d0b421dd436686f50e763cbc7a5c5e907b93d263d6871a9e8f1b2c3d74f458cb613b278ecf1d09d93d0e356820b06153cbe3068f2e9e5b163433886071e593d0613982a68b5316442d44f3f8d560f042754f3d8662049479dc317040a0bf279cc31d035e036c69a4f3782560c0279ac6ab089614f4799c3c709c93cc6355844b0a7a0f1c276471d8f421c72797c07f044d3cb60d785a09e570f1c22584ec9e5304ac17e4f278f5a1eaa792c6cf0f693c8e275865b06193c8603f81629e3f13ac78ec45108a6007278dc6930d85) (q (ReplayFast.packedGroup 6 0x1b5c211507184163de2837c06b011141b60d9823aa0530f04814506b8f4e41a63738162a0cf0e2c20a435f86be0dba832c68f0d79418e3948742a0c30da430287650eee1672238c3690c0a19bc22284610e961d143bb87350b3a11c42e483790b81417e0d381bea0bb036c19084650d661d243d3474d824a40ea31ec74d0c79416e33184490952408282cc3b70b81415e0f981d0a0ab032c7bb505386421aca828c797082d40861b49020a09f01bc04a504d8196412e08980f2a09311c4823c7530ec5411608c80e48ec33e04268470386621c943b04259808e1c0c12c50438b963f0e3028fc2a04313dc8108f1ca08306f4150503f8f5e3ea478e4f819f021aca71bc60b0d651b8670686a11c6d1b5607786e10da93c860cb8f20a07b167423087490ef140ee103831b0d663c8c17e50399f52133a81bc481098940d622484fd205f0eec26650298a2a139212fc53b0d79097612f825d00c9408623090198e721d8a806c6910a721af27fcc6910a861af27f9c0cb01e5096e023870304b53f4e298844b09c93f0e1b4859c9f33180c3594f8b8176067a23bc4a508ed3dbe10383009eb30d6c1c64f1d87763e623d6c6ad20411e863558fd28f3708148174797806e40a211ec59104791e4e1948fc28f231aac78e478f80563dba3c3c0271eb1093e2c7824e8f071aa43c1450f8c1a143a3c2c15120311dce0a78ff88b6f163c2db476f8c263fca3b5c61320191d5e1938f8a8b3b16342ce41b1804606c21b5c02506d50db6012836c8103007c04040ef806203ba06ec02101b9073601981cc86fb00d41be437f806a0dfa1bdc03506f51d1e3d087468e9f1e843b946db8f5a1b6a39ac7ad0e9d1c2e3d6870a8e5b1e1439647338f0a1cd2394c7930e651c4e39487128df31ca437c46e98e521ba23a6c76f0ead1d263b7874c8e7f1dbc39f46e78ede1b9a2f5c7870bd51c1e3cb87068e731e5c3a447278e4e1ce2381c76b0e051bc63b586f08e571e6c395463d8f2218f23c4c78f0c791b6e3c4863c808f1b6c02346d58daa011a392c7250e521edc35c47618a5a0cc409582fb0c760bf42f486390bc61ae43d787a10ec213522cfc58d0b3d16862c685a09e9f18347a7501d8c26407280dc59520353e2601c8f88a02f10a480b50118c224042803c611200d3ec63548fb09eef00e47bb503383da07427d6c5911f59130601c84c09ef71aac7bd4f798d5a3de27b6c1ed1ed93d7e0148f5e81c300a407041d38076074a0eac03b03a9076601d81d8871b00f41c646bf8d521afa360c6a90d811af635486bc8d871aa43614f1b8d523c6a0ebc03b03ad070601581c089d31aac27444e78d56139a187c6ad061d13b635584ec89cb1aac27244eb8d5613aa046c0270119022e013808a8357165c0d543638b2a0d8a073c02901cd038e01480e28b8f164c2e346f580521bd207ac03901e903e601c80f881ef00e407b4095806e0252047c027011d039601480e481e700e407940e9805203a22d5c5910b5516be2c885ae8b8b164c2e245c38b26170a2e0c5930b8106fe01581be838f00ac0e341c38056070a0e2c02b03890dc6016837086df00b41b74375805a0dd21b9c02d06e50dde0168376860f1ab418343098d5a0c22185c6ad06150c36356830c8b5b16442d645b18b2216c23cfc6ab0f3d3c9601d8f24a05f0c64817503189861622817c12b1ea23ca2049c0931efd40b619e8134a05702ac7bf5029812a01c403985fea04f136c09a5025871a16541b0865c889f17dc108820f0cba1136226844f0039408e8118e570ac63962811c5690ace3bd203cc5f70bea01e47cf5021878213b418285fea03f181c0d78222847b165c2fb81c304794076131871aa0370ea41d78362a03304e40a68c24a02f0ef420c5015807200ec16e50139bd6365c0bd8cc49c53002c00681329ad735ac714814118d94046214862e8e3710cc31745b98b1e187434581cb0b711b4e369871aa01f072c750500d84c2082c11e500b84a618aa73bce7f1b3a0ad473b50098e121bde3c386f6a00f009c0168439080940160a08b0ca00710bc20d500184a609327ffc42f0c5d3ff62248529099d3fee7fc8c2d0282377a7fcc139029a307a23ec47d0cb93fde103832705f13fd62bf819e9fe709841214f938dfe1c8239dc73b0c79093e30e868b03963e4c1274ff1835e2d3a7f7c42f0c511dde3c387768b6f186c2db4425884a1b5e36b80468eeb1dd43cb87a28f33044c03246e18f321b823c5c7a10f1618f236fc79b0dbd3fb618a88ba9fd722ac18a88c29fd313cc7f44a17946e143450b4fe989fa13e45014fe788820192387c7970e1d1e363cb878d0c793f963bf87208dbb1e6c36e4fe3823e02ec0324fe1817a01927efc62706ad3f7638e870c8db3011c36c875a8daf1b5c3c987429fb721fc44180649fb302cc0324fd78242019209bc6ab0d5a04d609b801102693f56133826500c93f4e3cf84eb0bfe114c228820d041200727e7c27f04fa0efa7e1c26f02563cdc26787250e521da24abc6a90d1e1afa365c68d0d951d4e3cb87528373255c4a981b912f217cc2f7833d0f071e0c35f4fbb817e01927cec7290e49255e4ab8fce92e31c443bfc7870efd255e7ce87ad0f3a0c6430086110c1e255c4b886690a261aca7cec3190e363e7479e89789f3b08142f78f2b12961a4c19f86be9e57) (ReplayFast.packedGroup 6 0x2a7a517ca2f146515962b28a99029a2b5a2b2c14f0ac947e6005804901152b7614c91ce8acb054c5444481875212022a9c55316822d1c2a58b3e8aa7154c5e5854f179d154e2b2855317a92b2656e846d15912ba622e8ae895b32b6422e8ba8a3ef28ec09489d8a3eb045c07451f382c247c63738722a3df282450385cb140947b606280e6a3d7038402591c8a39f16442cb91cea3d33d2438251e78022022a8f2c59b167547762b38b489463044c8eb4a2f8b22164c51885cb145d475e3258657093e102c24e4b8f971e1a7c3508b88971f2e3c3518bd68abf157c5a191d71681157e8ee85650abe2f4a8eecbcd0ab62f2a8edd1db23b9478e2f484d2a3c316442cb81f9038540f630283692079098e131862ea3bf16442ca8372a3bb2cfc2b18b408903164c2ca84810719476e2b385691795476615a8af0a3af155c59f51c9805247225adcb5b15d60a1c5c751d5823203a28e9d1d31546053457251d382a2055454451d1969a166c5c251cb97ba04fc8e551cf83ee070a5e3cbc717aa11b458351cd83de074a8e5cb2b17ba05440aa8aeb154e472606280691f3d0bee3b48f9d05f5471e2758a66a16719d485946f387561bca36cc6d90961418e83184208e671ccc3ad51c5822a12248e1c3a909851bce0f986f2a3830d6c1b9472d8e5a1d6a24bc3c70831124624884970cb946fe0f881d4a37b068c0df51bb816e022274ac24b1d2946e613c869705ad46de0e182a903f2170a8dac27d041e0c1a8d9c5c720ae17028d8c5b103f216a28d7cdef1876050469a51ad817a02fc1a94e8f98c63a3c10d8ebea11b02f484651ab8c2210f405a8400a3531844214841722c210028d3c0af209d469631285fe9f9b17f41078fcd09c93e8e32d8fa2a34717f410782110f2146860fb81c6a1971a5486550b7a06a13f485b519f867a255a8cecfd50c61466e30884390c51466608880f4a32f196c26b84e10f560c3a8cac33d0d7d464e1c590e32316128c2e38f8903e6005c0e85191822603da7d1c4ed079a3e8a8c7c44b09314636108801ca3170e2c34a8498a313138478f518780d20c2a874c6ad21d146161e38414a30742948c0c0ed1b7545fe2989028a2fb1734314517b8a7641928bcc7770ec945de29a86bca2eb07e40e3437787620dda8b9c26b0db545c6138865ca2df081417c4f83884e3e0a8b6c64f054145ae1398f41054204640714617837a185c11d5169823612fa859c6172165432e35690caa2cf16e40e587138f021c4c1614ff5817a3fd28b2c0c722b1458e06780cd0cb9458603380ad0129457e0098405815e02521fec4050be20ff28aec3f907d217fa8adc27d041e0c328acc11701c5455e08981f1059a0bd28aac5f30bfa10028a9c6210bfd454630785d6a29f15e431747278cea16c2371c7270dc5257e06b828708ba0a944af4dd1806a00c46e848c9a29e12b425588c8a29f234425388da898b047c262514d8be217f411d514b85e20d3216dc3e307e217fa169c2db0c9e0b4a3c4c77f0f114526068865c834f069c0e151478b4a070a8a2c0c501c50b3e69581591ca50b1e16782c70cb9450e034808aa28301d4099513f856a06840e6513d8cb2192c16c513b80d644e605c808aa26f07d40e1513583ee07027c2c02d1f0944ce1cf856501521092898cd431a6a086c5ff512f84de1762896cbc316d616d45eb512b859203da894c449088a28f282ec66d20b9449e33e85d8a24b193c32d849ca247180c81d4f59874a3d62890c2310381447e575828916b54476016802707fd446e08d80e8a23309fc1865117816a023a88ac11101ed444e0e785c6a22301a4099510f85821c2c382510d815a023a885c3392213187c35c510782f632fa882c7070519440e06d828ca20309ac85550ff867a43d285ec66b217943f613c833b061143ee1918e36a1f314fc28c50f7888a42ea71bc66b1c6d43d6184864f0d7d433e30290cea1e70eec1ee50f181b61192877c0cb01e943b613582c0a1d7081c79450e984f21972873c05901c5439613c833b060d438e34a838b0b8143860d786710b3d437e19d82e906a14376349833f0d7d436e19682071e6d43662ee86b286830d0486bc6930d7d435613c8306a1a7049c868c447099d433e1b485a0a19b06f415350cb84e6113c7bc46cb83961b2a864c3c50bfd410633a9040a18f113c18650938256424a862c6750b51430e2f284cca15b19b430590aca1830c9436150bf80ce0072829c66d20a542f630486b2a17703b4239c4a908e542e63058323044542de3048f80a16b043c079476784e60c322f1c12b0f26133c2f18766a16706f42d545df8d0e1d8c7d5878d0f6a177c7a650b18d2a170a857c68b039616e44b8c971057d42b618f86b2a157163c345878ca15309cc18450a784220c2a1f9c3f30bfd424e18d90929e57081418c8f2aa14b03e426080cd0611428e36d879ca14309bc365509f80c6017c263509d8c7a11ca84dc0ed0ebd42662fe823ea12f03b434684a70ebd425613782faa1273d4417d509186363852847c11501ed423605a83fea11718540e0508983e2075a843c05b00be067a842c63f0d7d420e08e819f00b60bd23fdc12f025a0c143fd5081824a0bea83fc273054541f66ea816f19ed41ee08880f2a0f306f430b85b0a0ef0cf48385075888a1182839c20b060d1b5e139865c8847))) (q (q (ReplayFast.packedGroup 6 0x2e2c36d53019db6354c22e8ed6a5ff111c2694fcb9f9617f427452fd83a60b4a3c5c4470f154bee8d18fa3061d46c62d891b1037d4be630883bd202e105491891c107fd4bde1de8611202e48c420052f580d2023289ac27325ea03147a0913505454bd6139916b0382017c0fb80e305454bce13092f18c2618ba388c2bf049a1bfc388516d8c7e45b2836c20920d94bbe137812b08921cec84a52ed878218443fd52eb941201fc468467b8cf61a1c4cf52e984a618c2973c6030cd2167a7d3c65b04ee3e9c27652e5878e1fea971c3cd00394b2622883cb09c910ee1e08f9a86c3006c1b092c8886b10ec21a52e18a66106296fc613041608ea96ed2d922b525c60e5897125b7172c2dc4f678c260f1c7b3517f889645fa96cc013002e04ca3b0c3bb09fa1d828c3c08d00d6461a37cc6f90f513f9e21f8fe6a5af09b41899080a2df09b4188916ea46b043491a52d58b264322863c6ad218d1fee35687fa86d70e6c1b54fcd84223f32905c5ed241544ce0859132a1771a3485d444f8d5a113a790c5091e41409601e9024a58b185496252d380b2451283ac66b20e9488e2f69222a2cf1a2c8b3518989ae462287bc68d21ed424e28090928bc714b42f147038a5a1c0a810c66f204108f62f6823c8f1f07b43c7400f875a003a7f0c0391fc14a4e174929287e30fbc1f8437d873a0df28d4c3cb23513fd608b8ff4a5a30edc8a852cf875e130a913c1f9244d4ae60fc92b8a28f07e48a3524d821e493291bc573246d48660ff926aa2fb17b490c512b8c1e45f2889c697222543ee28890faa24307d48904683822644aa2dbc6830b6d48c60339230a59b045c8a251c1874a4702965c3af23bd41e633a9078a067068c8194f6d80563db2964c68f23654b1e0b7817319c14a8613b92a0a58b17348be83eb0b514b06960860b11994b0e19e8782a5830984304901114054afe13090109e8f3d1c35c52bd84e20ba48204fd78d2e171a399c3b7098d1cb60fd8fd68aaf07d40df44b382321cca257c5570e5901162578045096549be05c808ea44f0ec49374733a44e48fa2a5c4690a964af439984b0a57b11a41bd50c5837e43140e052bb8be2106295cc5a703854ade309862ca56b038c0748011248606dc04452b3816e4a1a958c0b1209d4abe05e819ea55b02e41f79142a557047c0cf52a9823e3fd2953c6c514d10fb60bb8c94801f00b405c83ed00ca003c1b852a588223cd42504f3383fa3cca951c07700ea17fa927c0b9249d3eb67d681d2a54309d400e529f877a18442ff529d8f224a6e096801c87b318241dd84fd07b13f860888fe0a53309bc1618fdd05f11cb61cc845907a20dae396836a8daf1ab436b52978c22405c94ac0b10f2d41d62869074a52709c415050a3a0a609ac8514f6b8a1614442808a3709de4a041e08f6b252613927b5c3c10a7a3daa949c3c108963daa948c64d0d790fc635583f100d21e7c91c4f0f9e1e0fea947c33d21094a3613c833b20e53dd61748f74a517045c0719145019213aa8d4c0150032114409884ea9ed7184421491a907f60d6c7b5838d22fa4702944c0b5250f01a404452858a2228da941c61103fa189c7c283faa503144c2888a029e1f186404483fc8eb7044c16480f2896b3c3c3ad84b4a4ff183c2d551498d4a0a1c4b240d381a6452293ec22f0bfd49ee1ac9258a4f30b6c0455277804a0e6478752758aee067a900c0b9240149ce14382e6a45f004404a46e38af6047c2634243876e48ba11cc2390be6090a077c0ef0dc60dfa917c11f245d49c626d8518a4df169c2eb526d80220222396c72d096149ae09082f4a4d30d641bd526787620dca932c3ab0719498e0909261876e130a92fc0b50115497605a8088a4b70d6c1d2836e8a871a442a186c2a4b30e4c1bd525783fe019292ad0d70a89494e8b180f485cb077c172525180ce02b4045524f87da022a926c0c301e9492e16582c50cb949260fc8f5ca48f01a43c35245818a06c2921c007001a0192920c0050016019291fc0c701c50a4e14d82930cb910861c98420a47b016402e84c6a47707fc2eb523980d601b42ff52378766045424284bea46b12dc7e4cfc905cd46f60f691bc86fb0d642da837c84c7184c1315233822a43ba918c0ad011148be01380b500c93fa61c8835906f60dac39587308bbb3fa42ee4a178c1e3fba2eeca170a06141c50044118a2214042898a00845310442ff422184421774114522d8ae2067a2d2c5a50551011e023871905c5073637881cca457123c06780f4a453032c7c441b18236038a0d0c1db034206c2799c0bf1e65489e14e91d48ee71dcc5fb813d17fd485690a8153027a2a32912c23b048202dc04552238bee16442cb92190116016c05b81c3047548862368b0aa43f1d3c3bd4bdf97ae153c5ef521d80de3e7a595cba7027a2caa90cc5f72431481601c803b22792d369028b4d17020a2456a521b81362afa90cc241226e08fa90bc0670129485658c813b1531484e5c08153152d482e2fb86590b22165c321823f0476472490552119e1e1a9438b82e6a26f16442cb9136a41f046c263520d8156027455f520b8546070a904c10f0186038a903c2b5128d48169028ad705062b3a902c285050e2d3a901cb61050a2b42900c3ef011547fe012802316a547f68fe814f027a2b2a8fecad702722c628fdc0a10152) (ReplayFast.packedGroup 6 0x435a9d5d06113694e4681985c4936b1b144dc463da0c24e4431e89e5275625ea31ec51120c21994362863d1372449c534463d8a2219944ab89b50c7a449e223831b225d26d68308665135626d4223831b224d4eae98f93a98d8a27ca98fc95713de4c7c3a884470a861b044ee8521217518f62a186c10942293c290863ca723418428c8511275209bc36289f30a8612844ee84a927214ea64bd831b1dcd478e8f183008ebf03b429581270ebe411c26750438cca410a39dc6950716462c91484a289ab0ca413784470256179c26a85e90bca1cec79b53a7a2e61e725d6cfa9269a048c87a463d84de12a422286810cca0ca485d8bad0c79179e194826f0256179a9d2c117033d4be621492f8a6ef068c9bb42d9a4123db416c525f80d2497a9c7c33b271d4e8e2548d5a810f10a404391c107f54ba603f83690c0e1ddc39e86f71f860f7c30685c9083e4ba29d0c1af063a34d29cfd2a3026140fe296903f22154e767e1939b8b9218aa9cccf6d05a54e5e7a48770a66309c417482d4a1b704ac86d85e70e3e4cc426a53959e6a4e4e808851ea0c319943629061064a0cfc19d89f3127a1444092903b0c16182447592bf143d4e3653b90d78b9a18aa830d0610d8a4e4c86b89f30d8a4a3447583230a224e3c4b780db21f61e9c373827927194e4e362906121ae4e4a85cc51104a6098447590fb0f4a1e8c37b87392172118c0d680d7053d4e4e3328511024a0c6c49e8207065a40ec17e860b0c0623ac53b8261257a25bc13680db0e3e1c8c38386e7051a058416f819106a9435e349936ca0c31b1486b9061067e0cec4f95061864a1b14332833f14d224f4103812b1e520c5418c896f11d6184c13092bd14ee40443158a1f0b92418473a4f29825613e479487231f3a3eac3d49392a1af1b1428c8511272a435c4f98279251a4e3c475896f0646036c9c453958d8a144486b8a6902520bdc28c81351c4a0cb449e53938d66176c97f53918a32144478540859e6a14f4042851e8b53183c2d4538fa0e209e43c782e91ef218fc34b91b5061244d42f982a31f5a482416952e3a5924b8c272538d86124e2409184db23da05846af81791aa94e2e309823ea7130c248f68d5ca70f46d40e9478fa51a09e41748f7505aa48243c7538584da081c17f4b9b8cca1114254867f17361e32868cfc521a143ae0958f51065a43aa9c1c08d25ea01b42754c6d86d231b29aecf231e754c1e9ae9306a703287c53b8f4f12dd4dfe0158029054d4df62a086c2a6f70e2c34a91b2a18f1a5486353798a5e293a962d2c514f5021e214808721994dde0f681d2a6eb0ebc2635373802a499a94bd29720214dc6097812d1f3d4dbe348853f0d854db62a086bca6d7148483252d7864a1afa8f4d1e925ad4da629f8fb0810b10a4042536785b608fa97bc42925ed4d962e6862ca19b184421490cc9cc733bc6e4816f1cc54d8e21483bd07fd0aee15d878ca6c3056460c4389871246ca8b9c68122e54d7e23d84a0a6bb00b401585b0a60f4c1c993535b815e1e5a810c44720414c062229300a66b0f042004ed984064cd43d24c53837a1c9c6298ed8a6b3194c32b929e810b0ef43088415202e470404283fe810f48c420b4085810a021c04a4491807a113424880d4a65f1e747e28e75088e1e8c39c87a50e7a4cbc99c5357a4b616a29aacc6104363a329a9c5f50cb94d1e137866b268d4d461d184b49f4f09d47d3534fa54219729a3c445268d4d3627c90d0a5ff13e497f534b828230d25d7c0db0ff92b6656c8baea69305ec67c53478d1a17629a2c4a91e154d0e01d803d0b8d44be340912e87b70eec1ed534184f20c3a99fc05923cd13a61e3853309d14cf606981308f1f1e3c14f533b8896197299cc4f721e54c7e332931e87fb0dcc1fe53378022038a374c6e902c1314e1b280d708c9314662983d118a14cd637b8224a6673b1c8ea8d5c89a71c7c26993318bca1e32912c1bd26520054912532f8282119298fc58f0cfa1e2a987c68f0b854c0625484628bcf1d8c3b4878d1f3a179c1804f8f875e0dba73ac4f7261d353e98f8d4f2601366e27b83bb1f1d332673a8cc90312366a988c3bd26214cb6015802704714c9e39393270b554cae00a8019026111ce33f8472a65341e4859932787620dba866c3bd08013b6633a90cc98af3b641e98c5689271844249460d80fe18341124f8f9f1e4c3a6cacd5d18c2053472d4cc39b2a06246615325997a36440c48e5ca647032c3ad532182b2056c72d531fa602116c22f8ed4a63b33146cb81891ce14b1e72883ed1b8539460b9816f19d135469638e509a9f353c22c8d509ca339446c7818919754b1e9638db902ee324a98dd31702b24c6667f8d33031231fa98bcc3717ca0624605531582324512989c20b0ecd4c4621384189f47468c7d1830c9c0b130c2c14d4988be3592625c64d09d90fde6a48e050282312a1f3c3e707ee17fa2d0c66f06d21684987c4470776134a986d239011545e69128069048116868bc85a0a61702dc047435d86ba0dd2984cce71cb605bc6e05307836a00727d0d3071c89376e00a8fa09853376c0a38c28a60f311c09d8e008c2b48e48dd45af8b5616bc1d2835b0c2a0dba982cd531c1e050462b4389807a0e2400e41f183e2074a82cc4c323864162981c0b9250d41462fb85fd20a12e2e08a80f48db7)) (q (ReplayFast.packedGroup 6 0x176417e86030c1609a4136871f136622cc4a4873918a51c1604293aa8d4f14443a645e785c243b2189c1271ce90abe27d84470d0212a43af40858d4e0c4c36282ad055e0cf4042851914d213ec83085e68d4f1b1415682af067a021428c8a6909f625bc17080db06424cca2f3d2dd0b221ab433a86a721ae179c7be8545252e4d5a353c60f25ba16445348127127a1ab453d81d9039637ec753830506464a7c91288ea86270ab41578085067a1b14534844709f6199453b86030d021634851896f25ba14643538611010e098496f92f3057e18ac0db83b50b26175a043c611077a021a15fc6110d5a082c130936725e50abe0428511055e0c4c15683250cca449a157c085055e2792042c2ad0e8e0cf436280850d020c9433282bf0942296c25480ed0e0a25bc170826b221e1e0a382c33d127a1e343aa88ea857f021430786c5055a1d1c19e893d0d020c943c5896f05c209ac3c187090e0a1dfc38593b7057e29ec0e485cd21611e2e225833d10e6164433a82731f7e14f43d68a570a3e04b496493068f0719948814747855a1e2c042832526d21e543a38207276609bc15683250cca144418d89670c12182c50792bf11ad1d1e9b485910cca2774288844509521e0c87b87510e8e24c415d80db12a11e0e35585210f061af428f864d078e1392498c5110e8e3f1c23090fb06ca41e445d47838a424a5a042c0850d8a0ab43c1833d0a22184c308938104e63efc309861111d6023428f8f69143d021636282ad0cca0214498833d220924c615686650f161a0419293690a221e5449889ed27622952498c5110c061d34301858d0a2225444ee844521451e562888917276224c2042c6c5055a19943c1833d10e621c449e80850942296c25480ed0f1a23ac97293128f1b296c22285110646080c77c8dbf0a3e1a0c85c9010810b1e0c36282ad067a29dc3c6808511d51e3636282ad067a24f483090fb0f4a1dfc96d863d14f51e0e3c593690a220ab419286650f060c6c092934714aa448c498478393da245c4ee878d13961e0c3d190fb257e22ea3c1c7530efa43dc96d87828f171b141568325271a27ca3aac1bd27790c4e4f285190a2204d418d81251c350a3617080db06260a32353ca1f127a41843538a7b26f6296c295905a8d4f4b6c90f90428bcf435c2e686951efa170a2f2c6ad061a196494f44d38d0212a4295909a899b09bc09585e709a6478a157c6810d8a27cc15789cb1ff22774254852b206a411c84d42af855a245c27c84470d020c9433286111ff22774254852b21361d543a887350dfe3ea43ca84cd085240442f485e10bca18a4129878b0b92093415786a6973715041e38c4b26d92b8e309862a92cf259c17c49b586323cac4b3cf230d651e36254836920ea1d2c3a287770e6a410c87b8783a6d627ba26ac52b09a90ae610492b8855b0ab415c90610f063ed435f85210c9e41cc459878d1356237e27c90fb024e43443ce478d8a823ed23c1d061055a26d215dc66526010ab615c82ad0576082c3c142bb85720ab446f85110a3243d409186c10a42199415d854309424ed43c6934d0ec63eac3d390fb114e235c135832117350aee83082b9055a43d436088df210a3de45d890a5276a144428c81230a4246d44ab81d90d021994571934d173e1d8c19982ba91bf4eb4156478d92ce1e3446f4ae389422b8c49a4bb18bee1ab434880d322812eb60fd8f7085772ec46e482bb1d5d2e7e15c82ad1f6a14842a1893512622eb43a890f695c7293c19993448db709cc15380c522d5177e29685de855b1a0415c90610cca4a9c26484470d8a13e428c82ad12de0b8413580db06420a3438291730db64754571478d863e42b45cf93a6856f0bcc1788fd500ca10f431742ada0e223ac8da832321f63b9c5cf87a30f1a0ab415b8ec71d4e0bc40e8510385c209ac19091028bbf177c26752a7a54e0ae433292c50d8a25bc49e832101b60b84135828d0e0e1e8c87d88eb1e8647b41998d54a77f09fc0968308a58b4efc15c906120e209cc33a8309025a45ac81986c5127a23ac288832306663b9c750851f03964b129dfd2a70cca4efc362910594ee25bc301851105c209ac19080db220a414a9e0c11d033d4efe15c86ad20e209cc7bc83090bee1b1449e88eb0a220c8c1998ee70a3e136c94b53578c1e17349ab5105a20a1e8a9dec26125bd0f7e20f83dea777072c38f870f057d4e069c088eaa77309849ce53b5888e11145275357a6ae171298fc01702611cee19b897a8c7b112c29e873b1e610ae631e82b9276a418498f53b58c7a0ca415c50c38f461e743c68fc521854c7e196890888e70c9c49e42b98c7a4184332897b0d024ea49d689e5088e1b0498f85430a420ae415689dd08e612a43a887351f521e5478e86a713964ebe2e484bd885212f29b7d16301f1295e22584ed276a3dea31ed0610c7a4ebc9dc936f0942295c4d1851109523c2c36084db024a388a52bc26f26de255c332851106364d1c86c8a570e1a1dec9db8930a77341844da938d275d4ede34093b6a71b09bc34086650d8a144418d90d90e1a1dec9c68a7b127a4ede0e585b90d420afa9c6c31b0a2242047ce87a921f61acc47586010c0609849c650d98e3a3f1c86c82f89fcb1d5c7f285b8a76b0f0428f53b38a224ec618d9346a75f18f436289f3275b150436050d78c1e) (ReplayFast.packedGroup 6 0x26f44fa868d09990e26838832311dd06560ca867507121b145244389832a19d431f86c904be28fa0cac6c503290dde1e384ec85270f0427641b3860a1fec8bc81b31f49065631f86750bb227bc4f38647032a46d4184837714da4e3c14989be86ef41c44788f79042246d44a0887f0e164efc4df838906660c8c53084c12301065633a89e713de2504441887f0d920ab4322819504a60984478820306ee27dc511832321f61be430643778cea17644f389ef067626fc53692dd055e4dec530429d8c4617fa0cac63f0cea17644f389ef067626fc36482ad032a29b496e8293855e46cc1c58a60832b19d419d8941110621f4440887f0c8e191432186410c7e27dc5118d9b053a0a4c17882f3068e4b7c7f388f1221e18c4191807f06ee2ffc6168c4718ba316c06c819504aa0e642124d9b86ae06740cd89f9228a0a7c81985c30b8e17447ae49f99e3e15c47d149f78a2a4bb479f49ef8cea279c36482ad0cbe22fc4fb89f9064a25044f786a70c0218243178439144527be33a8941064a197c4f749f985d219d432f8941069e0cb44f7c2611ff924664bf82ac8e170cec3c745d98d8a1c2c4f7833b064a279c48c86750c862a044df89f914da17647b388f08bb3072c30e867d0b1e182c10190fb0f4a1e8c37f877f0bd61d4c12885bb077202441bc841d0a4214f42ec49f98cea279c54089190e1627bc19d89bf039618742c786430c82132409392dd03b227e4478860b04060c8c6cd8df714460c1494f49f9a626082c3098261047608fc14d8357016a450c3218641253d27be38589e7123219d431f9071236a27bc4fc81d90d8a26fc4788f4783960ccc1918ea093f34cc41748f95270d27be4f3867513f11c2e4f3867513f2279c33a89ef1232187438589e70cea18fc36288bf26620ba4288831b069e09844788e370f4a1bfc7a34ffd8d4e182c4784f478392094c1968f908e171c2c4fdc6c905591c2e4f3867513de2464385832513ce19d432f86c50d4e1804304860b144623c421c8515078209841fd91a924ce18c2385c9e7123219d432f89ef0e161b14536470b840e0c9438549f98d8a2a024f7c6c513ed279e31f86c904be0ab248cc6750d8a250431f867521ba242c04286bf067a24624efd2ed0a3d08ce21790d925623da411949d78a523d1c7fe497f8c7e097a45fc9bf010a27da3a8c9d713f21b2436289ef13f6403486e89df12fe111433f84a901da487c97988bf0ea2134c85d847513ce14841bc91848ea3275c3a88fc721f5487e4fc86c9085e27ba1eec79d1e4e442a10bc21707b9434e29190d2a3e30ea41c651e9878e150427251e384c24e2a8b9c3b524ad44ee0f781a903a144e608b80e0a25f09fc187512781da36ca891c3bd08520fea887c08d25ea0844186454b802201640724395872a152a879c4ff21e5430630890c0a1ef0eec2f550e1829a4c82249c6ab0925436621792e0a19f183c9b250a38cde433a7e1c61126c528363378fc292bf181c870466585be257a221c66d21450a36308862a810b1994288831b221e19940428a0d0d920ab414684430a220c6c29a906504de1b0419290d9268e1c343bd8a11276e2482221c28d26d22832146c31b0a22199488784430d8a0214288866521ee185c146444386361b1404285110cca443c18d8a230c06110a625c2611895441631f936c851b0214362828d12b1440e13793bb1fed43b629a85f122ee19342724a0d810a19943648411055a43b4882900d0636443c8818a0ca21f18242215105a1da021420886650d8a286c304831b08871acc221879c98970d5c31782f1189543de4da88c6a1eb094c86b48d5a3360ab2221cf4920c10a36194828c810b110c36480848887199487a90ed0a220c6c7fc8443065226d49a3908511a9430621c862e8887199429a902908861934860912ea1eb43d428a8511063643da881c329268d43de17b82ab06520d0c77350f585ee0aac09a8329024a0c6c1a18e14a1db1994340844709f2416a868c6110c524a0c31750b9885210524dac60b136942c629a9028a13706a40ec508588724bca840c1f506ad0c06137832902ce0c0283cc447088a294a834c20525d1185e1309079037a185c3b7820d249e4bca797c5cd0b593c86092906123e23c82369c6d31e5d1b8e7de86e2a0c309bc1949080a0b70ca42664ff784de3fda823c20705f10dc61ad8370a0870f1c29984ec9ed310bc2c483571ffe18c42f88f68846708cc1ab4f69a0ce07fc9684f29836e10dc2eb4dfb8c2609842fe83cd047e44e49794c538cc618142cf4c4b85e63f9a5d8c5370b01272e30982610bfa0f344e5823e973f184c4f6c261047208ec89d92f293bb0de42db49cba5e6110404549a384c21e224a4c42f0a66161a146d1e90cca09bc14649318f160d5a46bcc4f1c9604ec70447ad885e18c23cac5f10c551e3683487228f17016c02c82f4846718c49318588845708ac11985fe8f13184c7ff47839fce4bca3afc6950716128a3aac34306a51d3621c86308e8f09841ab47058b1e1e242dc43838b9e1a541c185c08bb343dc53042ada0c2021415683250cca1c1419e890912f6081c2ec89ab0e170c6c79445d9a0c202141568705067a25ec48483250cca17644c586090d4d176604290610e0a4da44d1867f088a0ab419e897b1212081c19286650c22144418d81250d4e)))) (q (q (q (ReplayFast.packedGroup 6 0xbf41b287a70dce135410b8a290466293428181230646065c0b1807b1f850bf626a865f0f4a1ddc0ca86030b3a172410b84bd14510ade19682fc842f1354526819506d208cc28186030cbe0c8c87d83890a1e1e9439e821684671354119835d056e23da1c4c50d21f627b43d2435d89aa08cc4d18a7c856f13541198a4d056e28a428681950cbe0c8c87d8a250f4a41a44fe42b789aa08cc53e829ba57e0d72119c2b704660a6c1ae83df136e19d449d861f0712148451143df8466190c32082b705360d7494f8201077a10a44748611032a180c33a865f1276187c1ef83250676288c4f8852106321ae46cd863907f613bc4b343df8c7e19d43218641253e10a41de933107be1bcc25e43df8c7e4cc40d4841700e21e3c10943898d0e1ae419a893a86bb10e430886750c86190494f901104ce41448e086151f850a6e95f8233832a180c32f823314862874286836906ba098414d86f90d6617243d287770e7a428c0d6876f00f60f7c95b429b84660d741308613063627c4989820b25be08fc14d9143016a0d5a1aec23311d2290c0ca8a1d06d2143430186750cbe191428f832321f601fc6308eef265e4bd41ae91c684670adc1c489a311a20654301865f0c8e272c47992eb0d661e743d38f490dce11942cf812325ea058c630819109be136c119459f9092212c79e89d9271e3e8c496867b0a42442a232d2eb0a3a318497a910f23ee386a1c4c2b7032a180c32f83890e961d943d290fb13961acc2cf89a3118a238c23281431ce9167e322859f0c2609847e08dfb25e6120c2be84e48f9713b42b884ea8b3f191c3e587c7063623049c78fbf113a22dc30f8f4d0a42167c7d14fc18cea18fc3098261265a0d5c17882f325e23f9c21f862b2686175a4a0c51d0b010e2615b83888d4f2434195891a87131cf43bb81950c06197c4e586a706d2428c1c4821713d90e2632f81950eee27dc50685c90c8e3fbc2f885f3085e18c4133889d0c3e0ce44a088c1271e0c3445b904f07123d324a0c941032927de30993b8842f17a410b49ed86464ba2491c3690c0643cc99786b3028e056473a901908c91a9e0ca865f13da273430183310d4e248a4f6c82b105a191c9c789231322187c34383350d7214842968a191f463efc2cfc42f078e125c119819d01290ade3d987af1f823f1c0ca86030cea197c15b86b309de167c04389cb8a22144c504459fa10a184c27786450822098497989ed13960a6c272857706ad0ade15b8777032a180c32f89f70c2609844f681ad2736167a4fbcfa90eee065432388f30646231418d8a0d118217242178fef0c6217c42f98267061a413c09190d91cea238a479c32311a10ade21c877f0eee4bcc8608323063623040ca843925e64e3c45b889d0f8e1f2c13386110c8a190c32086290b924b9c2dc81ad11e6173c7ea82b703360d4414f89f701be4b743cb83c52192105c1c3918c9f831ebc7e387b30eee0654301865f0c861904521851121f61acc474831b0c2609844f8939d04163e5694f8a1c9e971d7c1c59067222603c41e24a25832a180c26a8a4d0a22197c35987a50e7a1ddc1e78369214606b443e88f725d201fc7a5487d841621f2440c45d1aa9135651284d512fe06542c6865f0c7e44145338a3b21ba1af47fc89af0a422202512c63f232a135431f936d13d121f63099179262513567fc863f10fa13547fe8fc089ab111c4bf8f95206a197c31f812b099e1d943bb877f0d7e0c9426a81950c2618fc35e865f21ba4bcc95f8261081618ac836939d0b9246cc4c889230b7228927e0c87d12fe3e540ca863f1f824a3c4f889e1094e4afc81089cc9f834654460487d92fe3e5481a863f146611247e0812b099e1da47ce892d21ba21f27fed2d712fe3e5481a879b1ff940d627984f914853ff64bf8f950c7e237c7e0d19513b13e56291852b14b113563cd88d111b6135486e88b69897184c62544d58d1a13526cdc429077a184433a86430c82470462dc417252a4042535d2b10c6129862eb8630944311145104465888e0da427b846494474afc97c4a21894e11823fdc25f0ff527be29190969103294422284a711012506301865f0d4d220613780ed0d1a427243ec757133d21ee29590348ff74db45334783865a1a9a37cc50d141a1dd435945d9870e46ca1c4c521083106560ca86750bb229ac523864307121be419d833d137a2a0c3638a750f061ebc7e390fb1ece23ba3c1c93f0c3e21e443d8f4d0a420f1c2178fa3092e1c2e119819d209d1be633a81950bb229ac31f86f90c2609843858fff14e91c2e363936d15051be60ca867513ea291c1c4832511de178e87d812526b90e260ca86750c7e1afc54186c714ea17645358a470cbe191c1c4826104ce24fc47783390bc627d47df8f79012a17f486c45e38c161a9c49f438990f221ec1a9834f033a066c17882e900ca3f9c4de85110c620cdc2e7838913ea26d43c188ee871329fc17489bd071224fc844900e8bb319d40ca8a47088e13e42ec8a830df214b42f188df11dd178e838826113ea0d3c2f182e913791be61928675032a176454186c714ea291c27c86430c8214b421786f925e64a5c4778a210f363c744fa8fab06761ed449f8fc113791be619284f90a6e297c342893f0c3e049c4eb45d98cea065452384f9088e197c31f8ff90d7e297c19290dd067a) (ReplayFast.packedGroup 6 0x24ea27fcd231a4a091c63f41b3a51a26dc2ef860d14ce049c28089b709fe29d40d9896d041609849618a7d0d0e14b486b8a790c361ae43d78fa91f8e13442ed90528c1b13fc53a85911ecd1686289860920a513fe27f8a6710de21b42d084ff14ce082c18686591ecd13fe94689b70c1a29f434384ff143a24ec81f8a428c1b13fc50e8605067a41cc3278a1d036625b428990530f3a3f142a1937d14b221ec53345df866624ea27fc86f10da13fc32c8fcf1f3513fe0d9896d148619c4105886f10da0c1c1868123067a29f494689b704d613fc53385a1825e04b47cf8f6689ff13ec22385de857f01a400e41b390de184c43682bf0366299c50e84ff2626082c8bc81bd14ea048c0d686050b42290a15fc613057e164c2c8826125e64b7c794862a8b831ab494f45b78d564cea2cfc63b0c6e0cbc3928f6e8ad70cb449d450f81b209cc9bf90ca89a7036415084b3054d119606c827326fe06ca1eccf2305fd0e0619f8f1a8537356c22f8eec84670ef485c41958a0a434a06cc233032a279c06c423387020a6c119819501b2197c31f90dd0d7e1af4192852107b21a0436489d5125609bc86d844908473fe451643d98d9226621c0c29b032a18fc269936d146d0d9e092851320750a6e4bf819484ab0c148d141b383664c4a119d28f032b108c06c8233032a282c364829b148906561198423032a03643648a45079e09542cf88d284ab108c1198513032a03643648a450c8e191410a832304aa0d9a0cac4230466276c211823301b2065430183810cbe144c18d86b30f4a1e743d387771e921b9c62981ad07b20644092906102c2268406b82e9053d0f66211823301b21b2452283d91f82234a1ecc42304660654301865f0a260c6c35987a50dee0814306825306a60d5c19282e912ce09bc4d042338cbe03640ca83d90a1a0e0430186f908ca1b2415684230c8a10bc36692f304660c8c4724233888e08cc81e8521094a16021ecc56b0a1e1ac406c86c9055a108c18d89cf07b2167e10593130c2609847e0823f033a450a287c1950c06108c32f856b0b3e143c4e7459f832a0e04301865f0ad6144435987a50eee4b9c0d682f710fa0f6621189cf271e0f64492446581b21b2415684650ad614721ecc42313260ccc0ca86030702108c06c865f07b2231c51382030c3a4b6c0e5877b0f021d3c7e386d125ce1acc10c824c8ad70364364829b055911d6174835688e3080c0928317056d118609282fe87bf184421c8389878214541fd43818b3e172421180d9032a19d432f863f071211c42e193430b820f641bc91c108c2213c364869d0d421a7c522838103360bcc6258f6d07be28d425d8ed50b363a0a1efc4c9225214ac824887a8703213c1c083de88c30da422384fd0d3e11843a5873d124511c630185cb144e292c27b844706d21a7c230874b0e721ddc39e87a3214627dc23a93388713065406c85cb084611c430a819501b2172c211859f08e2289c525865f085e4bcc47a83890406250a23ac6b3043e23d2238c59f032a036421186750c7e0f642db86410d9e15ac4f580851362219428683690b9217048e083792686438c1c0842f20f2294c254867f08e241d435087450c621cd47ea82e908ea066c0b98e4c8ad715ac2db85c90c8e10bc7f786310be217cc1338419209e0c322b5c5b70c821b3c2cf83d90a1a065431f85c901b2108c290856b21c6294a367c5c90d9e0f1c2178a6b21b11b3e32290428c8316dc2118641147906ce0d990708c83167c1ec81950c061724211865f0c8a3fbc366842f0c2613bc31888d300fe0c8c12986b31db224ba2cfc0d90b92108c320859e8cf717f41fd459fa336167a320c0d90b921b2446a46158d9229ea2dbc42301b227ec2cfc6c9148915ae254867f08e113561a2830687b313542118a0b07b2273c0ca86030cbe143e3c1892489ab0364269891909a60f6406c865f0c7e271c501917720ca255c50085210a720c9419f89ff123e261433f844904de436a269c6c901b10f66211863f07b246542888a0a87b3108c8cf84d307b24c4c4638a1b0a3a0c8c0938e1a89a7108c8cf83d914160364322904313f50f66211919f07b2286c50580d913f61196322825487b31194091919f0846282c06c86450c7e0f643b187530d920ab419d899309a6285429b919287b3108c418883514160364322863f269a1484291852b055a0f6450a4465a33e108c26a84650c7e285483888c706461e3c8c1899289ab108c8cf8831106a191431f84d521c6462c3af83b7022a131c1ecc3d923251356211919f01b2282c29b89fa88cb0c94211863f12ae249419283330f1e264a211c6c501b1107e2e585b687bf10bc8ce43d98c8a10bc7a54367879e01fc887851d18c10d76296852f14550bf611380a30445095e25682ac84ab410c29983c70e164362119cf1d20421d9434f87771419085e1e390d882cb18641fd40d984661b1c26a80d911ee08cc52685030a8e065432f8261257e4bcc514841f06d227dc3bc873f0e920f645108a73272a299206cc4d5149a43ec26a821714520bf41b28611046603641de842907f6151c28c40d986ba0bf43d386e70d9e1e9426a8217145208cc52681950c8a0f042768521032e10a4191836706ca1bdc51486110a062244446860307fe01ec0b280d908ba15ac4a28203044a095412b842286bb)) (q (ReplayFast.packedGroup 6 0x18a44f88f25202a0a2c43f8a8111063f6c4788fe707660c7c53b912d1463159c59b428b9462172c3a8828b11e928c647b89fd05170c7c14548838b22220c43f80bf03f6192c32c86510b26190c1d38fdb0e5a28c48124b2b9116172c4494ad39496172c5264a7d8b26165c8e6913c94f347945974a758dea2d32535c9630f062402533c14f165649145754a59944e44f2521cad308ba2dd2513c1f31e4928960fa81c0851709b43388205035e407c804828a94432d642cd8bba943b079c8154a01819648724fdc38b1fad27de14282871d19250e4a1812890e3223c364887093e317dc87249ed8c5e279e1da85c4936f25e406d8a4c92ff25fc2b485671e2525fe73685631cd125b64bc89730b9625da4afc5f30c55250e1568a4492770ecc7f384c6924b0ecc7ec49198dce0582479c05300a200a401580570ffa3f6c79c884e907b0ab441e48e98a32147421c911c911b109c20d4865911a206c43288d5806e00f4801488d8a8e2232462c3c708392236025804f098d21f6027804b097d21ee01e8037077a3e5a432c86510361b24410486f8d1e4d0a432c04b009e14dc261484b87520ecc20a47fb805649223dbc039007a128a3dac08b011e184c91c47b3818642d23d8c5230a4e29ca3c7cee718d205646b3478d862e01fc3c68f3a8efb048c5cd477b8a463d423adceef1aba117477c474f867a1c4e29d86c08b771c4c2dd424d8c3a09323a5c60b06461aca39fc32b268d1c9629c86c28e170ca485046f9829a3162367c095209e429a31bc16919e118d688a83548c371b1c094461598ce1534635435b874e0e320d9c26d0cda259a094c93b036627c4092831b056e3e743d481290c2a2872094c129136e0d6c47481b313e20c6c30485130b421acc4b68669257a29d2094c35b11d206cc4f88125063641843908f9d0efe1ea449d812909de185450e86090b421acc4b6866914ea42cc2e485b90b9a29e230ac35b257e23a21adc1b313e20d6c2f18a428c1b03b494c45df81b21aac2fa83cd269d15ae355935309d904a60d989f10252299c3ab8f9d0f6e15ac2ef8a7c8ad704a4533861f0ad63d322efd1e90c9a1fea2edc68b220504a628081b313e204a418d84c9026a146470d42b7840e0ada2e2c5930b22175a1edc60909fa0f6a2b5c52f1e6a2962222c7a50eee257a126c3271fee072c7c9824c86b706cc2b589f0836721bc43681b311d2176c2ef915b21fa24ec4db844514fa0cf418482730c3625b41ad831f0c6d11160d988e90bbe24ec10190fd136e176c30f844514f2072c2e2860d04e60c3418485f30c6a1ecc37f900b049918362ef90fd136e25b4135893b088a29e40e5915b03b21a1c30f81b311d2080c2ed86150e1e0b0c30686350f661bfc128817b063e37da306c96d0bbe24ec87e89b714f2072c8ad81d90bb606cc30688e88c2b177c49d90fd136e111453c81cb22b6076430f85db036623a43d886350c1b0c7c75045c58bbe24ec87e89b7088a29e40e5861f036623a410185db0b9216e43c0877d0da21ec4126863504a60c241a9834f04e604742d5c1ff05e9111649d861f088a18d43d78fc703661834474447983f20702222c44514ea177c8ad85db036623a4184864f04e646dc30a896c888b177c87e81b310de21b4222830904e60d6a222c5df21fa26dc343893b0c3e21bc43686350f621d4c367896d01b209cc8638a590a5e03b42ef8273061a17cc436886f01b2431c52c90fd0b9a16ac81985c506f2111423c46cf9276187c31a87b321ea183c2e686ff0dee06cc474893b0406176c12681c90b8618fc2d581ad0c160c7c111435ba2b60c2418586470c9e09fc2f98211236246cc1ad801c8c7b09f4107830e8c6b177c19d89b71e9a14bc2968a591e62299a2efc635060a177c533886d10de04b40978f9f036623a4356863d00fe3e5231ec1b30bbe299c097812d0c6a1be419d90330e1618f4182886d10de1b3a31ec93b136e4bd462187250396313c53c82b5181e18f4260470b83660c8c47446f98c6a177c533812d036623a437c8a1d25ea01fc19d870b063a25b439ac0d922d51c2e4db87250e6a42d48ac870a8e6b313c61d829f17fe0a1c4b647258eb60d1c385cc2d181e03b40b98a590a7a318a37cc635060a177c533886d10de04b409786cf9f3e170231ac5db036623a431a86cf0df225b418e870b1ebe355406d8a428e17177c53381b311d218d436786f912da0c7409685db1d0e3b0c14380e71aa91be613c80d905d20a82367c635271e18d40d986f905da1b3a148c66d063a43ec06d87a30e0e0a4237cc1b3237a18d413c85df14ce04b416a82d31eee017c367c1bf034a439234ed06b215918d634e86cf236a1a744db85db036623a44378a1d25ea01fc62c831d12da143c49d8a7903b218d2367c86f10da177c533812d025e46d400e83c10a7a0e1485c469d936e06cc47483230bb613048c08a588c83336c0b78db08bbf177c53e84c90a0206cc4748323067a176c31dc5191dcd18de53c81d9201d18d60e58c448bbf14b42ef461b94ea46d42ed81b311d225b40e28615863e06bc74345e1835e2d422efc1230bb606cc474860b06461404268879d0d6618d431984cf1f5624ec3da910889a33f1479384d1099e178431b86b88bb7177c2ed4445888a290a306d0fb1485177e49d8333068226da2edca7d0672) (ReplayFast.packedGroup 6 0xcc21249cf8066273c2124a3183fa0e3c2e249f184c221fa4e7c0a501322edc55d80371e65270e0338097012926861588349175125b632c8643054644da4a6c94d144e0edc3518bb8901f164c027803d240a203c5138bb50b6a2efa4a6c6a1177d1b0e19286c30d6e003a42fc09b014e2ad20edc96d02ce05a4555400f83b6003c42f83290666247242fc1db064a17dc32c830685c70af457c400f90be076c192800f069d076e4d082e30b22076c4df800f0bee19642f686430c5618bc4f381f904760a8445c8a77129926860ed885f85c6190c2c989c30b2226fc00786590b2e27142e5885f04c2099445c81c1063e0a844a649778b26165c0f781d48bc3178459a496d95e205ec557488b8052165c2ca806f018a007233ec26f06eb08144b341db83b619f40078b8106ea0b844a2437585c6003c48086591702164c32182a105463d541ba467d8cfa076c44548f586420c6c4aa488b8642240233ec1db0fda19f418d888b123922fe57a8b0b0b6a2bfa33ec643001e196415085f7036e0984905830d0cf9205e5888aed056a2c5233ec31b123917868ec8b3086eb1ecc45f41db8b26165c17181d9001e17dc32c85ed03b60dd42f08b5d16c20d5c186867d047e02d440b811f033e15ec3588b6c902f003c5af86590bee0c344b6864316d61a8c4498979239241fa33ec00f16be4a24549821d02b22b449228b6b0d4623da2f0c37503b6072c2c982e3102e003c2fb865906ae0c348d385e116e6091c55c45e1801e19642c9864306420c8c4bb88f5054206dc905437583b6003c17185f70cb2164c33e8817039617841a4830d139e26841ba49cf97022cd40a7921323922b524d0c5930cb217dc186800f05c6190c15a82e112ee41fc3d991c915f62bc40a98a8a8cfb164c2cb82e303b217dc32c8b6306922d841868b3125622acc0b78af5029e1ecc56841db8cfa164c2cb82e303b2076c5b182e3068525b614091eb240522fe57d82b516c117862c98591150217dc32c85971ef241cc4bb88f5038a178242fcb81174e1a8c51383b7173919f62c982e30cfa0dd404289a08cfb164c2cb82e303b20bdc1a18b6283b71d440e5891c801f076c33e8ba7001e217c1a58a671691217e0ed8b748cfb076c2f6862b0cfa07ec007812103b619642c885ed0b26190c9bf862904ce0ecc7ea8b2b1fb519f60fd800f02420b8c17a4375950a27140e589448517243c194891c801f190c0ed82df05c617dc32c85910bda164c2cb85950c5218ac1298265068a098405f83070382003c33e919b087e0dd442f82a705162efc5a78bd685170b8c2c8859315a625b414588be801f165c2c881db0bda18ac1328261038219642fb8345060e0d2c31482e3139e34944f88ad31462087c6cd88bf18860bcc00789cf1a4a166c53c8567177128c65188b9c9b372a3c2b38aa09a4b47745eb485f85c62e647b8803d10bd348e6918bc098cf319c59e4d2397a216d45b44c67966216d45a44b998b26165c8df453d8b26165429e838c917f22fc5414b55976a166c5aa4acf96ae11745674b5195362a8422e8a8895a716442c98ad31491222e2fb86590b22165c32191350619205e40b888b03961fb25a7cba70cb2190c153911f15d611744b14a4b94f22d22521ca4316f5268652581cb1341217e17185930072205c44587ed23ae072c42f8b6b15ea11b45b349cf96ae159c59741db8b2616440ff89e705c6175c1db838f16a2165c0ea85f70cb217b4979862f08f20d2c1a291db060e076a4c9c993141628a404289ce83b7076c388c3230636230a0edd1ff166e2e745cc8b4f16c2042c054803303b6109233ec12911d629ec4f9893d137219f413782050c3a072c193871098a749040444acb876e289a53aca75029a04ec5654b9783fe279a513c1fd0b8927c62c8859313e223c243fc5910b2e2892171c2e310fe07fc2fb85910bda164c17485d713ce2d448e783ab076e47fc62590e518862d3c5cc8b9d172e00d43178a2706962d8459b81db226521fe171887f0bee314c1748ba721ca310a629c2e30bee17b41748261239e08ea621cc431fd5312e2fb85ed1f19310e18f831912a92d462c8859303fe0ec42eb4a75a00a2b32535c3b70b8927b602e805b0b890b8e17189ed0c9619643ff8a5986920b524f6c9ed0bee19642f6864314ea0cec31582a10476296437a8b4d115625e44aa860b0cc229aa53ac64b0cb20b542c885ed0b2618bc31583b503e6175a3ffc5930b2e473238bc1f303a516761da862a85c727b432c864305420d5c53e826105c629d445542e38cb20d5c53e85f721ca190c4f682a114ea190c4f68659054221fc155859112e61ffc4aa89010c1619a418c8ba7169e2cdc5c0862703c604245cc82e301521c5c93b8471272e16724f6c5910b2e27b40fa8261038127b62f68b7503f227b25a5c5930b2a12241c648839696166c5b2487f8b9217b4315859116a22a0c43f88830b92312a5a8c8830b92164c5a88c4318a62a14625cc4b171d314e4418c430b96192c32c85910b26165c321826504c2070479289f105aa0cec4fe82a106323fc44b64c4b94fa045490285ed1faa0ecc3144c438b922dd62f6862a96a322242e5888e910717242f688830c5529de18f8ff093e323dc2e588f491070b7c2e4864b0cb216442f6859304a607ec17482ef06960984133834512da))) (q (q (ReplayFast.packedGroup 6 0x6842a385710aea2a8c5a88aa107a211b41b542cd95122a2c03c83650cb2190c08e811f12da2a5c53e8b5115220a9414392068343029c5478097033d030e55280c3081e2a1a061caa5021e2a2403c8a8b014e2a3c1b285f50bda027c04e8a9f152a15dc3138aa701860b340d0840315460dec2cd8a91069625b21bdc07908be164451f850914090b363138aa715121964321811d023e475c4b68a97054a2a848a48a908343029c54780972459030e04f8a9f154a029c547857708ce11b4550811f0185043e54580a7151e045c087846708de11b45528aa10aea0684543809f01862a7a0d0c467014e2a3c04b85f50cae222c1668a9f034202ac2758a9516221512087c07906b22a2c1b285f50bda043c1ff8a9f013e2a1c4458a8d06f605fc552437b81562a543ff8a93014e2a3c545803f012e01e40d08aa3095e0f44550857506962a5c53e855d056a262a0d0c1172459043e0538a8f0342043c1bc85f50a4210720d0c0a7151e0684545436d822e49d20d0c88b151a05fc087caff1549029e050809b021e47ec54380a703422a2a166c40d153a119c237846d154a2a842b983b322d1068620781731549029e050810f014e47ec3138aa701362a1c3ff8a93081a2a742da82cd006e28040d042cd80f216442c9802b10ea166c54841a18142043c04d8a8723f62a34207816d1549043e08789c316a506663528a7e821f026c4e1854f014e165c2c891211562009c2fa841d033248dc01389c30b2e029c2c8912101362ac42a7819900722af403c8627158e166c02180970cb2190c560842d03422acc0f782cd00ca2adc08786651551068603c83590b360df439886ef0e5606841b6828108ba1bd4554419981362af403c80a70c4e2b1c2cd864b0cae1644555837b076610ac560849f08da066452a437b81362aac03c8359014e189c563859b0086025c2c885930de22b048eb846d06f6297442b87310b6a1cac559836d12ee07bc22e8a7d00ca046455446f181362aac03c859b014e010404b85910b262b14559837d0b6a1cdc43b86f10e5a44fc55b4ac5807625dc3968a7c8a9f026c4e1840b1626026c05389c300f2189c56385970b224484558859b074e102c5628b4b1582153c560807916aa11749048aa896ab16442178a3e96272b140b98aaa90bf01e41b28b550b6a220a053c0a710be2d7c0548b79162605cc2078b7e96272bdc569840f162605b45bf4b838d4604a25c0c1ff1f092dce592813915c92d965e9815115c12d865b0813f027a2e825b1d12105412d86592815716312d7e05380a115292d7657e8bc496a702a490d4b4f9482172c51f4b3b855a2572595cbd724422f22171cb5f05c62e0a568c5910b2e421c0e14a7783fe3dc203cc07915a229da58fc56302512c56088819e95a32b4403c4b118c960d2435f4aff8aee273a166c2cd17312bf65e9846d16092bee18c86b295f317dc32c85ed0c8645f411f834b05452b5e5868a8f028e2cda54ccad70286050454c4ad79512051c56b4af58bda289c3174aed978e2bb4234846b15fd2bb65e1846f16052b6e08890ee95a700e406582be95a30eb48ef4abb959a2d0c0ad8a8e953715cc05e92aa94ef477c1d88a318bda18a2361c7b3093d01e603c8bbb0d862b6c51880c5163e052c5ca4a318d862b6c9048afd22b228c459d40798d862b6c9048a9b163e01e453b8b3b0ae22ef40bf8afc953729dc59d86c3259a2b6a265c64b0cae00e401e849e897f00dc85f40c3876612fa03cc6c315b629dc59d81170186132c54d84db163e067c05a80af00f22aec0bd8afc957302d40cf4a9b8d862b6c53b8b3b099617d49454a778d862b6c9048a76950b0fbc28f4a7795fa28c63618adb02ce05bc58f888b1575273e08b92ae929b0ecc90744cb929a140426549a1a66e0222265c4cb129b14645dd456b87de49ba265c50b2509030e2b58bbb129a2c7c06181491535030e5de856b1776253458f84cb0bea195c27286c315b600a432585ed0b2e16544e7803700ce494400e83fb01862bf44d08a31149f10342514a318a16293a4e7c94d163e2ef40c18aba929b17d432b856b09ca1b0c56d894d153638a48e4494d8ad62eec3618adb259a055459d488b806e222a407c5930b2a0d6a2b5c6c315b6203c59d856b259a2c7a2b5c64b0cae196432181230ad6146203cc117005200e40618079015e067a407cbbd101e05b458f480f8d862b6c014817302ee2bf455d803914011b0e4e786c3101e17b453b8bbb02ba2e52361c94d153602d43618b8501ae19642c885970c86421c0cf8f250222047c5b282a315fa44f45dc81c3056a1a8c5184a778afa18ba407c6c3170a04142c98597139e203c8e68b64857f165c2ca8027057d296602f81c08d871b0c53b8b3a8d87296405e834717524f0432585770d862ef253bca7714b205340a88a9b255a2eea53bcb1f02862e5252cca5914cf17b43174a598696273e59d814f1729268623385930b2a11ac2378bb923e22ed24a6c1591729203e4d0894d05be0724325865913e2273c533880f14b22efc2f68593102227042da8bb50c520e9c7ea4a3196a60b7c32c864315b60a945184a6796a60b7c32c8643022e044456d82a5227a28c6143894a939f07f44e780610b89273e5138a3113e247fc05d81df00ae0ed41db8bb71772158c4e78a9b14ce027c90b8aba94cf) (ReplayFast.packedGroup 6 0x15f42bf84e515da030c313843924a2104403e40c380f2195c325849f0b222e3c5198a5f06d210e45094097800600fc061926f07de48c4087807d012e02241f880d4821f000c01f80c324de0fbc04b808900224a1c02180410b22165c890862714fa25dc95591d722b2203c1be840d102e2e340a28ad48187010404b92ab0186010c01f8041000619642c885970c86475c4078f6b17a62f1457e810f2242189c1508bdd23ea104c517410f8082010c04b85ed0bee08ec32c8643274a0a8c56840d58a16140494240c3807e2a1400140438086010408e803f0006009c04b85f70bda030c06a8add01c608ec006801103f610d404540d58c96010401f80030086030c2bb86570afe0b34576849f004e15dc2bf811d0bee17b41a58347047606640fb88391fcd030e04b93c08087000c01f926f07de48c4020804306963dac03ecb7d013a2b0a021c003007e109c937403f8082000c04b8043021e01f4061807906ca195c2fb86590bda00fc92880d527820d1c1c483070269043e04b807906ca17d432b85ed07f649448a184eb08222f3404f8ac280fb010c02080030c9619642c885970c8601f489082a5021e15ec2b886bd001e2d340d083490331068636289608333192c35e800f00f20d9456c86b715d22f52087c041012e067c2f6806101df2bd4314407d8006025c90b807c8087010432c8643008647d415080030082010c07780970022022c08b85910b2e4484860819e81df045c32c85910b2e190c01f80e516c601f2021c0410006010c01f80c3869601f69068ab5013e2de2021cadd0082000c04b85f700220d2c3c340418006029c02180a700060104061801124022d0c03e8b0c8187029c5868003007e076a020c003014e01e41b285910b26165c0208b3f01860afc01f803b007a2abc04e8b332242189c5258c6710ed030e0538041167e000c06292ad01862d0a020c003014e0102061cacd02ba2cda03ec14b166d010e59f8041813e270c557403f804e165c2ca84be8007030c051810f03420d748eb880f00062ddc57b80a316f611b40538b33012e4e94051807906ca290c03e8fe880070d740d091d7101e030c04c80a7012e01e41b285910b26189c0cc8003055625dc1a58af1155e2d045a48c67167a11b452e8a79209e2b7453a40038ffe06641ae86270342475c40780a7007e010c020807905c60d2c5a08b3118ce2cf41ac846d06fe03bc39b800303990b8e0cc80a706962bc20ccc35d0c4e06848eb880f014e025c53e897703320b8c1b68b3485c729f44bb862723ae203c1718b8f0b22164c4de89c1134e217c595436d8b262d045a48c670d4a2702171c96d14fa189c8eb880f171e269c1b68aec833329f44bb862723ae203c2f082e313e216442c9840d16062c2c45f837b03311036215840c85c729f44bb834905c510ae03c83650b220ad45b38b6f110611b43528a5e882701e42c88acf08ba095c5758ac90b36297a206cb89056a2daa1bec0790b22164c2098acf081a44b41be8bd68827196432182a50b22164c4cd899d128e217c5ad440d80f2117412b8ac9134d0d760d0810f0186028c05280a7167e2de41a58b8717962c4400786a30c35068620683a9018602941ae80a30341103606180a506ba029c59f80a316f20d2c56580c3014602945bc87ff1a46030c05280a316f21ffc5b48b0100f20d942fa85ed07fe164c5c38a7d056a01f44c7437d8b3626ea1aec10f012e4aac1ae437b80f20d942cd888323a20ad4579435d8766030c0518099014e025c03c83650b22164c5578b33006e103431387ff1662319c1ae872d0056292c43a435d96922bc42c98b3514fa0ad435089c0821f030c0518099014a029c03c83650bea17b42c9810f06ba0dec2bf880f0af215cc5788b33167a2d0c5a386270ffe11bc1eb8c67080628421bdc0a3014a029c3258b3f16f215d45e786bd001e1adc1a48baa86bb0d7432586570afe15cc5278aae86bb12e40d0c5ed06fa2de2087c64b0cae043c29b849c821f030c05180a700f2043c1bd842708260d7457885770afa2bb40d08b04882701e42c98b4116f615dc2be86270ffe2bb45e9912d07ae28421aec54701460264053803f008601e42c8859306ba2ccc59e86270ffe0d642368c6706fe284452e872f06d21d64258435d80f2192c2fa86570aee15f457686bd09ca003c0d08bd9158601e41ae841308ba222c572441380f205fc1ae845916490dee08780c3014a029c03c83650bea17b41ff8b3f16022f045e5846d06f60f462b8841486f72f2c03c8bcd03430f5c22c89fe821f030c04c80a500f2164c2ca880f24ca2c0455f8bcb17a2104c5e7846b02fe2c844458adf08ba28ba061c0a7151e030c54e810f059a2a7c04f81a1150d0b362bf82cc8343030c54e810f034217b42068a9f01562a541bd83a906fb289c314437b80f20d945528a8b0c96195c2c98595154212742359265154e05fc546888b16a228ba0d0c0a7151e15dc0d042cda3ae203a087c0c3153a043c55282cd101e0682166c0c3153a043c552848123ae06862098a9f013e2a1a087c0c3153a029c54780970c96195c290810f25561272087c64b0cb219442c986431f7a4092061ca8b0186043c0d08189150d068605391a7151d043e0bf8a8c8187043c03c83591516029c547803f06ca2a940618a9f01562a543ff8a93059a)) (q (ReplayFast.packedGroup 6 0x144856831104da06bc3388145051d0146188820504da06bc33886070f4a1e8c3ce86f70e0e3d24113828f02820bfa021c0d9054100b604e80a317e500ae00280390f3100a62808a18804f19ac27c8f8125fd00263088437000f173c3144005800a001c13480d926fd001e00280b1001219a4301802d000e009c3e9820700520dea013c007005a002433489b5000e00b400486690c06009c01580290d661e747a48ff70ede1ee2014c31b0059001e35880070a1a1b242818848800f13bc00280b1000e401c2898802800f00b401482df0086001c44787e722f60c9c2ed8884800f00b400280b1000e010c04287d900a245ec15f4051805a0214340802905be00241938971108900b601482df000a02c400480070086208c3eb8801103e1a04364881922f61d44199897080530014014802b053d00260038051005a001440e802b00110146013802b0ede0db4002802b005a0ee439387c301620c644068ff704de0c9c390871f0efe1c3c43c800501622034021805500a6014402b8fdb0d924edc433917b10e90ee600280b1000e183c240887886db0014015802d0fc600263078726800f1784002c02700561dbc0218053000e002402a8005111e1fe43e390dd063e0ee40e882f5102209ac1b68879035e03cc73b436d8fce00a4015802d0c1e13342d68849110a172434581cb0e0a3a8c22b8d3c800b009c015876f0086014c0148007000a1ff43e887bb21ba0ee430587ef0d921fdc80680f50fea0c8c19980ed1a0a303c6dd814102b60cf481d87f0800b0154029800521ba0bd402b836d201a130c19084af05c20f7a257c029100a201c25793a287bf001c02980f50052352c6d880db100a03b441b436d8d9220f2002c005004e00ac3b78043005a01543e6836d07be43942f985b111e50f7e013802b0ede010c3e6831f0cce208c13680430fd6080c305884f0a220dee1968966800b00141bd80431046009c015876f0f9a010c30587eb0cbe1e0c427437b804e00ac3b785eb000a010c3e6836d063e191c014802d21ca0cec2f985fd109e2ebc2888bff271201fc474887107be20c21b6c043063e1fac0298051001200ac02a805703a2205417a82e11cfe3a640d781cb1fb6133444440058bd618fc029805521ba465417a80050d920db2002c009004e00ac3b786bf21ba014c00380f300aa074400286c904be2022002c00500a20254170861b0f720c543208e9919b60dec12383491d69186e014802700560c4473b8c4f1a96086c75a8349029a392a2f5c63f00861ff486e91950fde1fc404287f28a9f153c2b185671a59153e6b785691a5d143641e886c849b081c12644bf81b614142568d74893f10bc2999184893b0c5c0d786d322dd0eee6a28c49029a391a15dc289050e313a0edc0db0575010e02181da8773198433687f880871274013802d093e02c4362840d0ff2010c7e1882a80871f9c30f850d0c1212fc442858f0a9e21e430d87c704060c7c71b87a50efe17ac1dc83bb008614cc430461b804e00ac3b7454f897e015402b85991e9e175c3e385298c26098431544bf804e00ac26688791e9e12fa266c60f0a9d127e3628810893b14a4362866b005a127440f840d07be20ac2868609093e133224ec5290d8a1f9c013802b005a1dac2f0840d0ff21f1c1ef882b0a1a42b43d2877f0c36127443c461b805600b430785ad0a9e17242dc88848bc300a4015857381b23d022a7c02b005a3cba294c6c510c21b142a7852904d61fe2294c6c50a9e1fe427c84470d8e1b143358529215a04a44d187c68a53002415586870f46430c855852910b64dec442454f8cd61334305854f0d8a127c27c88608a9f0364014802b1e821b1440f44cd8d8a009c01584bf8ede1f1a257c0db0fdd12761b4849c893f0cac18c867c893b42b43ba8f2c8903210c4068085103910ae01886d488270e2c2eb440d8d8a186a1f8c21d1cf90e96304876086ff060c0bd8d9886fb331c0bf8c9086f700a40158d2706eb38ec1448e4a86e337848838d9285f70bec267436d84be20621aecd31269637aa171cbff1a5204ec68a42cd88920ca43408661099a1ac497742bf902a213c447808510450a4e305837484531a6406c82710b6d076e362884881630364138937e806702c430880b11ba2183c0ed82bf1ba600cc6d582930162183c7b68d9f0452305c1e987bf1052086c2cd8daf0c46376215fc0331b560a4c058860f1eda367c1148c171ba20e9c312862106e236bc6ec8dcf0436166c3e242938c2602c2114c0b10c2600bc9188ca083b7373c1d28370816302c40178ca11ba22c245838228816300bc65081db016202cc02d80331b5637440d481d30b7e18b20edc02f19422c245838796839b0e8412c410fa236036491f40c38d26097a04bc22d20dd010e50b842f0b92277420a4041867e1c9201fc51f05261462001c03f00060104580809f01562aac57b8261246101060208003150a00fc5828f6b0083029c01f8af100822c2c02182cd0aee15f42bf91d715da2c142888a2e808728c4020c0a7007e2bc403c83650bea195c2f680410af615d42bf8b0507f613942084041814e00fc578800300f20d9432585f50cae17b42c9859500822c0404f8aab24a20fec2b8849d24ca1052020c5f50cae15dc2be843909ca1044582403f800617d432b8041007e010c04b82cd0aee) (ReplayFast.packedGroup 6 0xa1c6ce48238892416a084c555104502a60f588888143041408180fd1b1d027e421885f02ea05c4647409b83ea07ec14f409981360264052809f17c9026661880991981026e05080a901362fc207fc10901fe340a056c037015a0192023c2b5008d22f60178c98916b05dc0b78dd8913705dc0b78d0c911f05bc60b488987464842442c24504923202441c611224521e61a58043224208c4009925c8ebf0bc43af48778bda17d41ff48759866051c6f44871986e37b40a38e5c83c7078c75b81e11d09078e0f181e71cf521b614282891d01219e0f192728ee70b8c0a9877290c732f46ef817b1b2121860a1814717f10b8e7fd82e290bf36146f0816f195d210e421818102d605f4648484386e205a40b38c9686ff0df41bf816702da328241ec83d10850df642f837f06f9217e6528d7b031237b236dc6db19aa2fac10f8cca8ce719cc87843bf877e3e6a134c11d017a09a2267c4490a56133a06ec10101820a1406e485b834a06fa427d163233107ce81981f30fe50dfe0b4837e9093005c0088212908b3a4476782871acd03ae075901302ce05bc65a48439bda15a4718483d8aa215546f348399c22347c1438df0906f05f46cc4801824a049c4f2473b8e76200452d852b14d11e362848125032e1e32374c03b03e601920cac197032a049c374876888c3065c09291f308c120667fb88988daf1b5c40c483182b2054c699482b8166413a414c037007a1072400c52d26f10fc674783f10432087c62643f187e2310237ccfaf1ad10b3e37c82cf185d1be637c814f1001208e2b485671e29207e6318d5f029a39722cdc21f0b361bb240ec18b1b052066744821b18b91b6e36d8ccd04362fb2028c96311a601444ed473b8a4e14942918a5288e70cdc19c88f886570cac4f9847313710cae39d832f0656242240bc8171dee155472b48178aa215a472e481586660cb419c89829023247419b890287230e4412d480d9b1a05bc65b48099cca372c0b38e26900f0ce447d4805860a1702376c6ed11e21b1447747939d0e3b0c1438d548df31be46aa427584ea0702376c89b101a23b434786ed26da2382376c80d11da1ad44038ff911ce132486e88b50666202446c8805117a04ac3768792901b437445a83331012072c7fc88d90a82238440288bd040e09bc79b8fdd0e151bb62b086ec901320241c088b4901323bc40288bd010a233a403d17b11e1177e1e585de900b20143a788e6900b1b2447746ed81da14940c786ed0ea627bc467479391b22384224889b11ce14941038793116a0cfc92a480389a6036402f81f7247e0a8a400cd2b02a630023a2c0db08c61d147e281948fff1a847bf47fd83f207fc15247f98d9228a23fbc6c914c91fd62e685a88fe707a4021827503a108be05c822f247249e23e9c30d22b6196413f87c483d309c402141cd83d207323afc34f079307d4021438ba022146a0e7d01722c243320dac1b51f5903c6392862e800b1a5c9a189fb0716438c0e780050ca611341e49067083a01c48a94005a1c627ec0f981cf07161a5c9a187d309321d7c0788115078a001420e47f18c1e18ba3f7c08d011e004487347eb80d204c23f3c26b215d1f8e18d82b6800b001449247d9800a24ea2efc0050bbd1f5e00292fa84ab001412a47d3800a3d2a3e8c00523391f3600289f88f8f00144ef47c5800a43223e1c0051f451efe00292e2892300142484435800a10d23ddc0051f4d1ee60028fe68f5700147f047a1800a4a823ccc00525391e460028fcc8f0700148d14777800a3cca3bac00523951dae00291968ec300148c44737800a4b52226c0050899113e002844e847b001411e425d800a0972398c0051fc51cb60028fce8e5700143d54727800a1e82392c0051fa91c260028f1e878b00141e24707800a3e921dfc005077d1c1600287908de300147b146ef800a3d7200ec0050039019600280648cfb187c33e46db843a08645f346d7843a086461f46d5847e083410581308d4f1a9c19a832f13011b4e3348f988d97195c32686530c8a4dba34ec00507663eea343c3210d3919be3378922893b14dc7b4431586661b2a102c205093906ce18a81b28cfb1a144eb42c78cd61e0a03ac075058d19de329805680831a4402046758c162bea2cfc61f0b3d19961c892688ca309cc02146438d221c92320c5411189186e06c907e8bd7036436b45e181b24a4a153c0d9054d0a8e06c82a28bb7036433b4033806200ca2d8c0d9228d16b69518f608b4b0c5c790450d81b21b6a281c675264d1336288905c897b00141db81fd1fc512be06c85a4890b08c4959448192f226dc47b93a11505115e874933c87fb04a415689d5258240ec49543df863641821dcc00526e21e7a15bc125056d0dee0b48c9e86db05d40b88ca085ff15842ae8e6a858f0014107929a857f12f480881fd08520ef420a929707561712152c0d905490a86242908e8227044c91582c701e603dc24a9162851f17443154269800a45ca014c5130051088e28088628377038c00c805b00c606ec95a83fc821f19843358a3a816335a464281891a0d015e08d810e80ab09241238eae80a7335c669824519dd0146188820504da29240d786710c0e01448568055051e014c17f87210dee056c11340558c0e01448568311040a06bc38487770dee3cb4111822704a60f5c8088a0a80a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6252cc2d90f3e01e41b28ad114b2275c98189c294b31e7c32c86570b22165c9c180ff15924c548a28a5900852b4603c836511061e7c56885f70bda45e40db91e304c2200c8a1862d00ba1712581c20b23c5223e61b888f17e91eee6788dcb02de39923adc7bb05450b6616c894285370a6c3ad4aa786420c8c45348bb86460c6c45d4967954e259c7314b0186360c844a8493d8d8a24f257fcc2d0292377a57ec2e9273207a257dd1ed01fd2bde57b831f1fd92bde4a88319114d0a6e14d845908b6355a52acd491e050b6616c8554845708ac52a42d985b21512579c23715e302e4937906f05b520de41b8dec95d7192432a82d695d310b42198f7095bf4acc1a9492785e60192401c0b922851d8645c83291185134e06c91708153043405444ad89a612b4253893289a724b4255892685b325fc214855505b21c243b08f6708164bd407f8ac9262a4e3c2f5850d1fbe4e4434d42d992fe10a457486ab078e10b456f84eb23520dbc229864d0cb61914219842d15d6200c269806505e60d447ef82a3068616a416c4aeb81ce055a1b1c3ad074e0d8a574c43322861aac07f9315018a0d5c312939e95bf0f1c309872695b30bbc176806491470c8c4514ad58ace2f4a568d22300d245f2564d1ed25ea03fa560c21b1c7925fe564897e8aab2b042aa4acf8d8a04a2562c43d086e01922aacac50a9a1554736420984120072564c55d0ac215647334ac18a922b02563c6ab1fa12b1678c85671ce12b062ac85611cdd2afe66381871b312af630985fe956f10a462d4ab5a4620234937806d0831280e16d862e910b155450143d7910a0f5c122824917d10f5e1eb8bee910b22140a08ab3956609141248ca6956732bc1238df8910b221469f82471909298654f8a6095631b243638a4c81df17b40774aaf9bae4d2471c4aab8302061c6c54aa99b0232ac0b78ddc954f2a9c0b8816f19dd2a9e6e48175193d2a9608d9374953f0edc1d98630953b00dc01e841a952f33e40b48e38952b17c43174a938c2218ba1f0c3e10c5d2a06009931e940715447344843a63a2a046eb816f19f120467988518901b060c65f433586520cd440845f98bde17e41ff437f82520ab4501437d86fe0df4406817310852a4652b85188cdf112c79f44f989f219ba546d2c726490dfe091837e90cf041443342ff8a920bfa517c0b5145d0e8629d9310872f0e841cb4a8b822e2ae233bc64d0ced124600b8490839b02ac0e64a8997b62d140b68b26950f0ce41988810950305cc0bb8c9e94ff05b40bb8cb494f335b4715814118dd29d61af925b0945250e09486c5128529762fa841893e730bc10d8e3e93df0acc1588da887af091c62243278d4e0f5c4fe832713890f5e353894487ab31441ea83d71da5263e8de905f05a9055e0ab898f13de34c409e8d1c93df27bc0a58d0e931f055c4f9814f131d055e0ab8d2913de35720abc9f31cb604e470d413f827e04f40ab8b26827f2e8c09f8b1a94ab07d40e34a4fa56603fa3c2cd5d1aa60a0c69c47758eea2d221aec35d0f0a293c60c815b1a1d293e0a4814517f1071e13a81c69497322c5f98141196925de0a2897694873d0c837830a947f3064605817f186d28be8f3915894330314888425d84ba46ea500c4270b0d22d645a8cc887db0fb498d932487db0fb40a9814f11362f821f6ce5107da207a22ac29923410d861b0845493f709f400e49f989b603fa4f9c15d13de05146ef49c181aa03aa3c2c78506ba04fc0aa8bf692ef056c0ae8c1e90c305040a2814318c11dce30c823e80ab01546c38cb1030e388202ac77300aa326a3b9c18102f637121bdcc871a1205ec68c415182a20dea120c8f30482396a0a8c15112ee34b20a8c15106f50d763b9835c86f738bc6b881391cd105460a8813f1a3103ae43080eb06f6404a02ac17d19d5014e02a805313823b024f7c15102ae04fc68a49679b2e061c66248b5916a259c6514923a592376a1f9d2cb07e523ce479892318c204ec70d49e58296057c60c48f3827a055c47949df9c3e35840a08c6493bb3afc72281731b59275e2f685f507f5270e2f685f5080509d61518275053d27061258e96936f136c28d499d84121c124c7c1431bd525de0a28de68f431e841514971a29a106201ac0310069259e0b98cfa924b018c492493b80ba0164261492580be130a430c0eb1b151dce3c28d1d02763012171c77305c621849b08d0e9247055409f8c1e91e7054c6124241986a051c6f5405580aa014a11ac5ed0bee0902116c22d046a17fa478c8f111e631940ab8c7891e7054c0aa8f0091e330e472f815f1ce523be787808a91db356409c8e1691d317c484c40ff91da03fc4748bf902be34c2476c8ed02a6053c0ab8c0491db36540a8815517fd23a60ae90e1186903fe61690e11a51028607f80a08b1b16342c78a8091cf36c476182bd1d3108de11b927c872f0e741cb8f1086eb0dd46908d27050634a245ec021004a007c6014035806a22f2050c0a119fe040469348e1871a105246cc0210046007c5fd48cf875240da462c8c51d9a371415a8eaa918b23146da82b11b4d231615982bd1d390dc615982bd1d3d027e04f83708cf717cc33d48bf82fa377a421c177191d0dc61b88843194a061c6bd410382ce05c40b98e2681ff040c07f488984321bb21bac375050a0a1c71e485f850a) (ReplayFast.packedGroup 6 0x153a43ac0b9150a1e7c5b7483f832e218a11fc0c50fd500b6016823f069604d48ea8c4c87ef2d1c2b1805486bb02ec9d2413d958221d40a9813d184508fe016826106ba0fdc11f85192199104e1a482e287ef0d740168267026a0fdc1a88b1504c2228c20986a915d60c9c5c9441384c2099c04480130aae023c30892390a322c4453e8f6b18310fde1a48c4c87233f0c1de8f59156d0d760168267274a098461881350a320902016c35d005a2b9c09a82e3210e4f0408e839121ba0bd21aed1d500590ae629492f3076a29da016c2b906ba00b45738357047e02f454942b985720d721c8c0bd0c622a54057805b00ba151438d84170c1e104a1aed01118b600b4573823f826a2e8a016cae7026a23a428d802d047e0d7405e92f0847f0ae4016cae711d2177428d813518b60d740cf80fb107e0fdc0f3821525e2184c294840f149600b4205802f14f208fc45e83911ad5316e9d2835691d32b9c30c88e90a32100c11f8ae285730164074423f84720ae411f4c55a3ea0d5a628c1431bd1313e05a93c0989b14640ab4c4783862e7a61bc12705b92b9e61b8ae7188b404488b4ae7986e2a2c09a901115c6184c317851b0bba2e7c8f08ae7045d30de09a8c37188a0e2c0ab4c45a022152a61bc135186e055c95f851a986f0d5c822801117fb4074808808a97ab03545b94b6997fa2da25d1c51b0bba228c4794ae795ce2c9c0a18ba2848b09145ea4a7b8d8a29ea49ecd69029a3992124c249065730dc49e8128864f0cac36483269887355470a81451dcd302e105906e91cf302c4738dbb056a3a82568c5690ace31c409d8ad098832a9c5a8831d178523e614388f8938b271436489b8983330643648bc3064e2112147c28f03a130fe2f9862e98772e7c4518b5126aa3af261cd2bb0c5d30de36486c712890a3e14781d8986715a42b381391c59025e05b8096983b393c0aa8c5497fb2ff40a381591a252ff65fe8143183907960f581e51cfd302e47382b30562368a38bc71702a604f460447179816051c6bd4097812e4c322dfc5bf0e2d30c607480e700b249b20adcc5902b6355260ccc19065621121b8c37113de36da615cd4b189e056c7634c29a0ae4ada5fccc2917f230aa614c13d02a6307215ecd031a760af46a64bf9828e3772122c24517f12f3e08681051ab52bfe04e80ab19c927960a68d0684b3092412c434d8bea2d9a12ec25d069923ce6308bcf1c3520fe982883f029205145fe483f983a056c689483b8a2214044cb4241848223cc4f28afe8db304a4156883b107e1b6223ec48708f92fa6352935091db2fa447640238042008c69a48a38642228a560ce59158238625fdcbfb1b211b5e36b8eba800b164c0024c1f806200bc64a4c1b9c32317c0a08d5a91db23b472b4c198252300e362896e9803485459b4bfb9a0a05346074ac18276317a436cc2d15823912141c86d1a6e0a0c6a64bf9849233425fbce171ab2050462e4bf38576086c8d74bf1828e30c25f5c1f9037d2fa65f4813d029e34625f4cde7028634b25f3c9f71ab92cee59d812897c33a9c773824b19cd1b661cf86d897b7356c1438e8a97b33bec2368dc297ab3a5466a4bd19c3a357c0a08c62812f02dc04b915c979f05046ae4bc99a86311c0a08e00844f06bc30382268fef1b1c3fb4bc38d8e2f0a5e3c3231151228e18d88a297871b244bc43d9945227f42d0826d07b12f06190831b11f52efe1918321115511a6234846f1b7d152e046854b011d2ef6614813d02a6306a5ddd231202e2ad25dcc58f0c3a43da336c6610cda2592200c4390c2210025dbc661176b19b44bc4baf829238525d5c6c5135d2ea63628a50974f1b1451d4b998d8a284a5cac0650e4a0a3a5c4cf492129253e7798ef108d636f216ec3210636253a119cfc31eb208ca0f8c1f105b92e1e01f84e687cf023c0448af122ba0f9c308806d07f5233e08d88ce96e72dcc5a14b85a3fa2cda5bfc11b266d20c643d91f8903f207c4188c37029e301a13ec20f04fa06aa5bdc26f21252a7654e8b7910961f425bcc5f10c512dde70a8d55028231625b7cb6709d52dae13088ba96d3313c6a581411c112d9e35585f107824c3241bcddf02fe3642404c83710112d8e58d8de1031635ea5afccbd0306377a5adc0d909a64dba43bc07906ca21da3b5c76b09d5007e010801f17fd2d560fb81be93a3196443f82a685772ffc15d8c3a8957276425589d095572aac6778dc902f63892555caab196a05f464f4b47968e2d546e3817b19d92d560be8181193904260848b54967b2cf4257817d19412c867188ef7028635ca585c567161504260848b2096ab042473785511ccd2d4e0fc81c696a31b1c36488f68bab17542e9806496973bd471681431add0d7e1d6835e966b2cd471a4b479966388c0c38d88967f189494a4b138ace2c4a59ec181095d2cd66bb81431df52c262f8862c906f2c2441b44af99e2389c0bd8dca855308e43098ae3095e0aa40d190d71f592cce827841a87630ec43744b3184e20a8a31bcebf19d2091c754417582ea05ac31b41759c4e05d465b4b099612040c6c681791b092c862b1854d1cd52c6e0bf81851b252c4e2a68dec9617158c6f34b0982d6059c6e54b0782d2059c64a499d8d560f1c4ce8abc95a315a47164ac984ce296682784968e77226c64642d985b2296406a873b0a8a)) (q (ReplayFast.packedGroup 6 0x16c02e85d70c5908e604181a7989609848f08ae282a31e7c5ea40838472015401690fd02a20cf47a18a430106461a0a8c239005a01540a88c311516082c130830d04fe41141ab4151834e054402a825d07de08e4016915b06f602dc2ab8a4306920d1447689430ad20dd45e1437b82a2015412e83f907de00b43568c3f1405069e11c802d21fa09740a8820b00aa250c1f7915b04c230a49de830d22c218c40fc81a70ba613142018733156225dc5e180db0ac60dea262c32b15622f0c0cb80db09fd097628f8150810701740248059010602d43c5825c82a3054411c8055005a131405b8c0b0bc913168088151847200b487f8055047200b48fc86ad22c2054410586130fa5054688b854b011e0234937815100b2004410884310f1603cc2b280eb0aba197a1d1c62f25e2184497a42cb8d5a4c0c401820b05b508e60168055047202d460585c124bd08e6016805504720b2c9598931250d0b2e02a806904c22ff211cd28d25ea4acc808405580aa1964165802d0bee0c32072cbbd1f41015602a82cb21fe00b202ac2cb005a1b5c02a835d022e0394957827f03a330fc1864055847200b4165915b16061b5c84381bf21fa074484186ad098a0c2418583a30c8e17cc1339295162a4aac02a47338f56044461f911901e51316165802d16060d2479882cb071640442ee8c4111e508e636b91f5059600b487e86d7222a3ef4262915b1606421c0df81d121061ab411c830906160e8c32385f3252a01564a18b69168e1a8c02a8c4117862d4431388e7235e06bc93f89bc84731b5c1a49011005a2c0c28f82388daf0b2c17191d505960b8c88d813d0dea00b458186ad06ae1b54351812902b62cfc620883e8dab2fe446b413b9b26304409d8d848cbf04a436289c505c225ba2b2caa90aca32ec0bd8d8e8acb05a40b38c9285af15945478b3702b22b320f8c1f105ad01de03b84e3026514f68e98aba880f20144db42cba4e22bec89c802d16060b2c203826725622c547b5878f0a7a153e6e0818719cd14f655383210d922f1a203c2cb15f60e8c01643fd85a646e40e943a3a10e0d3c08e82f5255e30fc87242cb805a2c0c57d9139067a08e6620823884c7188c2d642138c4a16b20b5c6d702d622fc6c842018d42387a0ebc0130016004410687c4812f23b481188bd0a9e158c62840938c264c3405c8262805b00b404b809303ae30c41008267274a090426c86ab11463004073851f002e004430882130bfd09660ad894283cb07643518eca83b31a8434f8ec483af0984100415b827a408c5688b0b0ac62fc204bd1ed012700b404b82010176056c0499161033e012c7de826126160f0483782a90ad60962049c201012e0d2c0ad8b6901764aac58a8349210e098404990dd12ae228c0eb8c1b16ee239c351890d065a2602049c20104c2025c1a5815b16d202ec0cf80fb25562c541a49087005a1aac451801f0a7a306c5bb8807080e189c8d28b3f06561a8c19389df10b61b5460f82ab07460794049415b84020b148138097040202ec58a8a8101764aac1a58349210e098495888a3037e30ac0ad82cb21ba255c0ec8f6b13de3a345f088f91ab90b2e54c8bc317b615645f34097805a080412482cb02ae1aac130930b0c22228c5c28096859708040168249058b0984959424993f20b8a100c2490402313c8ea802d0a821d541a9820105de29e4124802d0d560c9416582c502ae135c53e81570ad613bc3188a9b00ba03bc32e88a30cbe1ccc81183fc95cf04946ef8ac19b0605bc6564a9ba022023a53eca790402055c12492f105de0bb405c9201085a490253cc24900d22ff480892f482e32b14401416b82e205ac6c146d79ca636ec0b38e14849309242a0802c87b323d436b8bc084930f641008a7927820d1c05e80af187e4e2c8ea88a316ee2f2412486d494f308048ea82e307b308040168f5f09c6136c5408a7d278202f453c91ab187e4e2c5aa8c4102b62a641ec8c3a95330cac094832d2751056e0ad8ee694fb08047af802d09b60d4c53cc34701fd14f65b48c1b0dc62fda1fec12907fa0ab409289d4840300b42a08200847b18c48a8862e84030d5c11e82011889096635584170a7a4a7a100c02d040208f41ab825925e125de195894317862ac406d8d471912091c6a042a98d561e7c5b384eb0f6a18449ac872720dd0156371805484b302d40cf804b210e1aac12c856b2402184c009801100d61f1411d859103850966355879f08521ed211ec20106ae31545b4823d11460aa45fb8259015e4aac3718c1a900f2a6458c46e38d462c7a12cc8a317922fdc0558b6903ce007c36a86e3005e2f3c60d839f04b22ddc1a182ab0d463dfa371c8a3081e1b8c47946d599062fb40a08cac881f25dc5ff81491a290aa611e820106ae315420788a3255e047c60d88a317922da4351812916a22f0c5f991bd0da908f69788357210e08f4309820118aa00b435580bd0f2e0aa236bc32f0642201a154c2a90dab0cac4a18ab11786036c1908bc91a7a091c641420186ae0804944806917f912fe3089334880748f495543d996a2157436b4201805a136c62a8201114608e67b589431562357406d8bc284034bcc1ab802d09c6421c26d8c55153608e430986d5002e070c8f18201024614a486b92270806250c3638bc3156223d425f83d891d3128416c48bd9866) (ReplayFast.packedGroup 6 0x8d45c78129047e04fa11acadd027e08d214bc2130342046403080b70c4e08d41ae8552846b192c35e8acf001d084e08c8061016e192c32b84a1241e0ea490484a283432dd405b85190bda18bc4f3805f00c204642fa8657052d04660d0821300c202dc3258659069625b415286bd169a2f0c08c421396ea068405b8a67034f421c4f341a185ae02dc03081a1034e17b415c8628834f192c56586270aa61af44a1413f80f2164411a813f0426159c5eb8aa10b362d5a08cc65912da0a8c5a68b3a80c3018405b805480c3069c030834b0cb227c4021406180c2069c16580b70bee19642c8859700aa0464021912101720aa4183902685530aa41624119834e07ec165811900c202dc193856b01722b144db432784c2069a030c06114610b2e05b8113034d0ae605b8a84822719642c8859700aa0b5c89082a680c3069c05b8a271f7a069c513806100ba189c05b8113057209844d080b8822749c408942c58816253432586570bee136c813854521ca1b0a0d3c1a7034202dc08b85ed0b810ae605b91c910ee26da154c33d204d069e2f680b700f20d942fa86590a3e49c402a8113054642349e040b7816e069c05b857d02264ab416b4297a28a13b20d3c4270af215bc2fa8657241214748eb84ed101e222c20e41a189fe0d5a05bc0b70bda06845658628834302dc2f6914e83331b1400740b7816e066496680b70ae217dc32c830d25e6299c43f83490696010c451864b0d7a0a5c0074199834e02dc32585710d7a003c57c8a6713a221fc1a4834b03322d340d04297974a1adc5c841a7816e15c48b08a5c816f02dc43b8589052602e405bc1a70cb216442f6859714ce448405b80430c522bd403080e8816f069c53380b702320ae44d041a7822616442cb8a6722424acc32c82a7034d0a4e26d851c84c70c64149425d809601240cf42598af64aaa0dac1b500f108fe8f1887e805700ac1be423b8bee17b411d807906ca16445d08b7d17ba2d64510888883bb077c0ee8b70827f08d403c8591027d08c61188b410ab22d0a118c56115a9084e2b38b9c836b116422f8ae082e301e41cc839b179505ae0fc8042827f2cbc59b8a8f0b362d2209dcb651681044e5c291fd161a050c56640b9a42a2b5a04bc5f50cae1f2c2088b2515460504572407780aa01ac04b807701720fac1a084c080ef015404b806b00ee02e606c86a92412044c0ab82a30c9e196c87c8b5a80ef05ac03b409780d6015406c80970d5a4824089861a812f01ac05c813f027601ac05c805501b24824089829f16620a8c13b80f300b2025c047823102e1025e02a80d900d6044c9048b31054202e409f815707de025c4a1417180d6015406c811324122cc41f0413f81961faa05cc07724120b8a03bd027241203fa035c07700d61aa405c80b702e21ed205cc06b00ee06d405c8a930d52147c0ab80930fdd02e603586a900ee45840da80b9027e2bc43da81570c260f8c0638727138106d602a816b05960b141d1416b80d21aa409a8131047e138c13b82a7090a2bcc1d1415b82520ab45a740c7801a1592035c0c700ee015409d815b04e64c4c186806b15e246ec61f413b8d56146409d415b80ee056c28f816b02e302dc130906f253d05ae9c9815b818e01dc0ab815b016e0984837929f0fdd056e03b815b018e01548b089c10cde46a422584c523f24ca427588750552177c584805d00b61a542eb413f81720fbc3da413b827e2d14587814b1671031e03b813b00aa031c2869315090a0d5a063c6ad22c2015413980d9018e4ab426d85450a2e12341f48416818f01542b9861b03ee09cc35680d905e6056c23d894312fe031c0b8415b906223a209dc07700d2015481381350262458400688e90452250c1a1850b12cd020e63f815917c901de02a825904c2099c03b813b0d52150c04190a9094205ac0ad86250f2e027a0d2c5b510b104ee02a825904c201dc0d282670b8a020c12090a9036a0c9c408813b094204f40b5815b018e1fdc2b38bad08da0e9c730416b917605aa0dac07706a1069657e82e90c1e036457e81e91eea0b4c34b81b4818f1b2436388928107171403b931506a101de12c826704c2171402a80d9068a01dc35486bb018e020c12086d5036204f40d286a30c4a1e5c09485190a7e20fc19188c881070cf42a0813480ef09641a285c500aa036403b82410daa084c14b8083034a2a949af85f90a3d069609e815b1705020e13282610c4a189c12e90c5034a020c28c421380aa09641a285e1008609cc1a14077868a099c062904f080e04dc03b8263042623c4316897f02521a8434f8c1d1db509661a985e50482171428f85190c220f0435584b3086e0ffc5528258886f17142f2824100aa147c21e843706ae0464178924301c512ce35d84b306ad197e09488690b9621aa316c8cf082d17962e2931506ad1716171927101fd101e20390268b834abc31741518b822b4c90481508b83482429e44ff8bda13fc31545a9809e01342e245658096038a27fcb970c5d136600b80e2898b112c79f9382892b49942e886ee891f2a5420b43eb892a123c2f543e186860d521bdc61107c217fa1bac2670be61c942ea8629075a16a2147c6c7138906a62f981a9051d09761f5851e84731b244fe40838d5613648d2405580aa020c32c85f7005a0c3411c93030bda4acc2c98591250e))) (q (q (ReplayFast.packedGroup 6 0x1de001807687cb000c23e43e380060f9a1f0c00313390f760018b3e845b000c11643bf80062bc21dcc003158d0ece0018abc8747000c269422b800608aa1cec003273d0e6e0019252846f000c11b437f80060efa1b5c003109d08be001822e86cb000c22b435d800619da114c0030451015e0018056866b000c2db43278006124216dc00325290b5e00184928597000c7b342c5800610ea15cc003253d0abe00185ea8553000c91c40d38006034a14bc00323490a3600191628517000c8b2425d80063d9211fc00305b508ee0018796846b000c23d4231800616b2109c0030bfd0816001865c83cb1acc81d879d1712243a0edc2f105e61ee209fc2e10fcd031e063853b0b11031e2c48537018e162409f85150a42076c5d485150a421a1495f8ba70d8a238c49b83dd21f5076e27781270d8a4afc0f288df11b6076c44e41e5925a28cc0edc3390cf904fe00185150b120ef4290813f147a294c53984a90cfe184495f88e5127243ec30582c70f4627ac3a986ad1f0e0de455b413f8b12077429084ef03b61d8c3b48fab0e723e743d3874b257e23dc46e88d3113e04fc15787e31172437c46141dd8cc219ac52641db824e4d342678a348183494406041d986360c8c46041d580060d4c1ab924b068506ee00a801b07961c12041c083059d06d640a828a8353032c82a918f01e9016697a8058834f04ac33e4059a4a20234047837d0022016407a41a586620ce448d41a1866208120ccc1d903ca3bf2060c0c1013d065615580ed098236620bac73b2631039e07391ed08a60dda0adc15b02e3330c0bb81731939056e83e8e6e8107020c40f4151928a0cb44fe413f91a623740ed88aa82771ad454341238a5e1db2081c83702da05cc6c1407d901201f45b181031b09020e0bc818d010632f208cc7bb22c203ba089c17916c503ee07d8113030a05e40c68ca4822703ec0ba8ded0302331a07dc0fb022620346f0411382da05dc65740fb82ea399207bc2e9166103be49e8c6a818f14742998588818303dc99f80f88173048c59e40b78ed63f2a054c2ab0669029e1f283f2812f44ec0d4407d82da2c6a03cc5491109017e02f81ba805b293c0ab400f89ea0652001c003009e012c00784c7000600b409f4003800600b60078f6a800701e4001802d0bda18a431583b304ca1cc203cc00f014e000a030c37f0d922822001c06117a6003c0168079004a0d9432c859100fa270c04b8bdd016e47d4904828100062c1401880a910f208ec56e8b8c816f01845e9807915ca11745ee8365138616442cb828d22421a7c5108a46812f01e41b2806113ae069c016407d80c200b403e80b7145e025c55140b780c202dc5518bd300f22b9422e8bdd0a521a7c97540b7805a14a488b407d80c2003c01689ed00fa4e94572407d80c201f45518159174101f603c806117a60e6c0168025222e4944517821504c22b0c03e8ae516fa00bc083825b03ce13fc5c6400f816e003c32589cb082245dc0cc400f80c201e41b285ed001e2f740608f830171030601685ed0afe18a205cc06101722a8c060809780c2025c01640c180c22f4c03c8ae508ba044c1e9842f1799003e030807906ca030421789d7001d0306016857f0231003e030807901722a8c2178bcd07a6018405c8aa3005a003c04bd2cd164a051c5d0400f80c22a8c5e9802d00f22b9404b845d020e05642c985910a8e16545038a051412198c30186b30f4a1dfc060837924ca107c806800e818301845e9802d00f22f141ac836b08ce2b6c5ae40b980c200b4517925f15ca2c940a18061174100b6030859301de00b401d803d0b5202e45a18c670a1621aa05cc02d018e00b4025804f01de0184263813f036a04ec2ad8840814f427c535402d8172018403c836501de0304030807906ca02e44eb81510766029c07785f50cae196426381210546035427283b9005903060a8894d13ad02e6053815101de018495240a780c22d0c053815101de01e41b284a1247a427c23380c100ca0ecc4eb80b8818301e40308a6b17ba0e7401285930b2e03ec08d8121022a2b945c68b05018207ac21582ab056a07545b640b981de018491e8b43017249140308b6082a3018407785930b220544118815a82a30544030877482a3018403c8365110601840778151172e08c4094928100c22f4c3518b8c82a30184077855f250203bc030855f02e2164c2c8859516862f4c5e680a70216054493283ab0de6119c513923b16da077436c415180c201e40778129055a2d0c5e9810b178a054425887590e5e49ea0a8c0ef00c205445ae413f899616a401e803b007201842c98bdd16da2f145ae81a481df10bc51880ef023317b4565862e822716442c991ee8173018405c8b7281df0184217858a8173450c29e40b780c201e41b285ed1f05018605c80b704ba018205cc0b700c2013c2be80ee816f018405b80b90b5200f401d80390c96195c2c885930f6e21f4576885d10aa215c42c85cb17be319a05cc0610016044c90080610172136c7144113816e01842d4804f0232483c0898b74823316a401e80390b22164c26591db10aa197c59540b780c200f401c864b0cae02dc3db81190af22bb435e819910b9046603080b70cae192c3db804b009e40c205bc061009e15bc07740618342046405b835d052e084c0d0811900c202dc2fb8a310572) (ReplayFast.packedGroup 6 0x1c7c3878753032a093415086c900fa0cf4400816885432944537868d01da1c2c832868f22f607242908129261e171c313837908ee408a0cac93711321b2433089b5126a13bc0ca424f9e562062100c68d104505be1c88085067e0cf41a4816f049e2daa0b7c391012204ac1c6826f010a0cfc1a486a9064a05a480682c30a42424a0b4c345067e0d243548129040240b46ef8e09195a05a4351816f1c3a38641508d8284034ac416d8e090c4608021c8c091071a09bc192852321250e36048833f064a0b341c68261072213cc291879b07271b2445b43918d9226ba1c6c2cd0122021419f834904a60c94130824f135604a448488b30256198410383190c163cec3908f9d0dee1ea4112867500f613bc27e90cd13150c061468f88859b1504042834506922e6c1e381190832107405f83a707190246042833f067a0d240488981049e1b244bd424fa01a01f603e8195885e14ec2c34091867a0d24048875120ca45ec03b40918692024403b80910d76097a048cfb1010a0cfc19e83490d520b0c2508091123605563648916812316cc7a98261068a072c04880f902aa1b2457b895105c23a620aac129118227844a98525063e3aa2048c1cb068a0d24192815501220df40eb815b025227842b3854d03290246129809107ba093c08486a102510b0e03e81ef0b0e423c1ee88430d622a320f7c3eb0b0907960f781e4855b04a4156809682ab0d141a48e4102aa4ac46d081671be905567208ccf02de3682042c345067a0d2401c8037010a219441081d70d761b2412f881a810b0d1419f8349064a0b3404283190e8e1ef2042c86f058605543f480850fb50b0e4438085108d0556103826f0d16072c30e81550dfa1bec387871d05863dbc01d8037060205ec65c42cd8692094c1c982cd07221fa2166c86f006e00e41c887e5151a163c36487e10a7214d43ee82cd0fbd0e4e19f82530faa0d2401b80390722204c54686c90a76202a1c8c86f006e00e41268887151a1b2429d886a85bf0fac2c1418f87260f4c831866480b315c402c415586a20d5c1929000812f2b3c522815513aa025c02a8fb4812f05544ea8acf148a0cf47bc8acf148a24ac0aa89d512ae0d042a180971482266451690a51f7105565678a451ff22b3c52290dd0722257451680f9159e291486e899901da1a34194826f08164b0418d812507be063c6c1871f1f3a064438787a905821acc16f81550e8e0d5c9598c0e88171984094439192863fe486e8999145a0ca42058a4121ba266413680ed0846233418883911255108e86e89990a5217248b3892a881741942058541146d102e495820712ae0c9486e899904da3cdc38f870f084603b420b8128831f09bc0c785210a5e2914832892b14821d5c7ee8314831f0ca4076818f0dd61c743ab892a85f310ac4e4831b124210ac4e48b99142a102c86e898704de0ca421b82f90e3e1c3c390877f14264edc8bd8a10886f10ac4e48207124110ae2058b990e9e2852205ca0f0d92284a07cc0f9019a10aa078c7b901e10e5e3c091670da205ec1284391840e1a240e5860c854b0a6407180190a050826364890c83cb40cc3f941dd841a08220b4c17716bd05360a68d3318fe060c687414d829a32340b48d1e829b05dc0b68c7c824712e425d872481eb458417140a187d6006c25d84b90e4a127204cc125024e27aa03ac115238a130c20a83b716f101662b683ea806b0254446401b87d615e42b6807d127624940a686ab0a2a077407a81e504f20cec94683ef0246016426f84dd209e006c56c84d5203601d200dc09905560ff40508d5123720b4c00d820f23e2068c7c7829d006a236445a81eb072e1ffa07ac11521de03d4261801700220edc5bc870483cb0774492893b03ca413c0918261151a03dc45141e58d560df404a83c706ee004c979823b1096196c3078ad903820a944518103820638746e181671cb9053649285790ada14741c8814d06fa04d496c833b03ca0ff20a6c11502990e468b092bf25f244ac11941dd823645141ae926116f213b208cd2b106ad01f61f5807d03ba04620f2c121029907762b686ad057e14720a6c4c3076e466a091c63124c60d5a08cc3eb00fa15b4847851d026a1844089837d068645843549065072101f61f5807d127615e42b68a590f8501f628a83eb0af215b427783f3024614542b6807d029a264a03ec4ef0ada01f40ee81190636276a0eec609029a07740da89db024a079203ec6090ada1454847811900fa102a08cc56d029901f60da83430232491403e440b88160b1c4f1414da0ca10da08cc40b036a0d0c163811901da260a091d08f0d6a1b1435383430876048c0a68991139a1cfc5094123933e048c519414da17a05343ce89e1126610f67a487e288771ad41a1835304c207620a6c609094a42f43d1873920ea0da40a6912b086f47c424f414d927e0b1c4fa41198232364c6838177029a325c9288c1082272024089807c88571ecc8c882a2884f183c50b8fff0ba61c9220fcf0d1e0e11746b4440b8816251220bc6810bcd102e497891d010a243a203c94f08d22f621c6cb9b0d823fe4832833d209e0fcc1c6864087e74cac0dd43ef8f0610c21f5c42f018d075e0ad86a31aa1000e00181d687d3000c8a9429d80060a721bdc00306f50e4600183908127000c04943e780064d6a035c00300d5)) (q (ReplayFast.packedGroup 6 0x246c33080910c26225c13589150a560c8c85b426b812217c448d826b0d8a24741a690ed0a6a0b0400d86c10c9e19340cd87cb068e0e868a282a28123246c362891d0a761b040488ffe86f3246c362891d0c221aa486082db074109ae135891b0a760de2135c34d12260e8c135852b12290e8e47d83a3122a09ae135891120521934160c91b0d8a45dc48e426b92360de447d8381120609ac48d82e1069a244c076867f0d820c94160870d1f8e16821d1c91b0cce0d3448984490746244427e902f0d8a1d8c48e838120ca240c88087508747246c1bc86c100fa43021bcc6c512390d3648d86c90d8a245c806891c85d704bc1a642c38286397212fc0d30fd508062ec81dd040107a629b84988257081c5dc410f85d606dc0f440978d320e8a030ca09021e025c503891f0c3a018486e900d130a27fc19980ed0e260cf44e3826f0256459c1bc85c90a7610bc1614007800e123402d80f0800f10fc00340979412043c504868f04be025a087c6c51415030e2518ba7147a0d044e980c3132e105c4d1810f11960c6480680f9145626d419480ed1b7601f4860841081872e9c0618a3c812f1b2404b4361987e09a44af4341894a0d04494938f067a41dc7bc8361132e232c84d8f4714710d064ad8321174e28f41a0833d1252265c199871301aa18ea1b0c27301b21ab419e868f1eb642a422680d306c1105e4e98417094b2e9c51e441792b6128c19489a3119645bc38f870f201a28ac07684171475128e04b86c91475127622585311ef613b42bc8a94816702cc11d4493971648cc229904281a315e41f540a1839e288c050819b084d002e00580d08007002c001422d801608b2166c00b0599028600580a083bb002c0ee44278016109a0edc00b03b5048e005812287e7002c1f940f1801603c21f7c00b07dd006e005801a8377002c0dd449180161d6a1bac00b06e909a60058268891b002c5ca448b8016175205bc00b016d12260058bac88fb002c57442d980160b6223dc00b158911de0058ad888db002c3d0437f80160dfa234c00b1701119e005869c88cb002c25e445f801629da22bc00b0fb1113e00587d6889b002c287443b8016119212ac00b04a910de00587d0886b002c3e6442b80161f1a211c00b21a1107600587c28817002c3df43e1801610d21e2c00b0f710d3600587988487002c121432f80161e4218ac00b0f050bee00587768447002c7c2420180161cda0c3c00b08990226005844e80d7002c396406580161caa027c00b0e49013600587088097002c1e2404980161c1a01ec00b0e090076005801c8077002c03240399816455201bc6a30dc100360c38d8c801700dc01e800d001608042bb80390692123a01cc06b001a002c10085710aea00ec044803d00720ce4362885d00923c2c784846d1b91012601d800d0092002c02582010ae215dc362804d009e144c111882d05f612fa035c03b0d8a1fa201dc00d007a00dc801806b00161fb4006803b006e15c418a805304c22f8419187ce862b01ac288885285f74bcc629420191aa0032044c00d007a00dc8018537001b012c024819f00170224714800d09de142c28885130402025c413800b0801080600685130a220f04413400b80920d3400591f90096013c28a8fd308723812006c00b05f60222005c00b006e085a005cf6b0112136c006800b006e00e4100813105961f04191930884031b1c044806b00920034005820110e6142c43d808b106a04c47148197062a136c61a82cb00fe1f3a18ac06b040221cc0448e290a160bee01b80391086137c4144201811200dc10b8e28837305cc65f40898092002c0dc80890096003407182e2837300dc01c804b009a01ac04f81b906864c4c1308fb6837343f403581b910421b1441241b9806e00e418d8ae680d7080401c81b9009601240cf806a840314ec0dcc8d5009601240cf803700720df4006800b1f6a04c2068c0d113f604c20d3c489083504ae34581cb0b75000e30986ab00060f82020c12b008225a435581b8825704a40208969178643744a588ff26d225943be840b12a60ca41378f6f0e3e1c3c9b683150d1e25d2020c1a712ca01040948ff917850106020897911fe187c380840b12a604ac296859f040218e484942018a5a04ac35c87030f5e1ac481c4041834e25943218041064a252c211841c834f140410089790816254c47f832f034d080628082fb0846102c4a982010186252a100c12b0892080217dc4230816254c095844902524374279894b040309bc19482010d5e0bea211c52b1ff2259220ec40b16f6254a205c40b00aa3eca205c74f12f2102c4b481270a5a140420e879d11fe108c3d78fa9269a2582211c61f22163d34319894b0e964a34454441d8a5a049c38084d088171ab40dcc1b907eb085c16d8ffe87bb0fd451743d3830a05fc6dd413b827606d21dec0af274905361be920902990e466f68e1d029e054c68f8c27241245841be438da0f64454348828c86030c04245908e86e7032c83d433f82221ecc079827705450b361a791ad124d0b0e5bc8414854348042b586130005093e0cf8515026604d40689072849b07fc377422d833a066c0324195885e2ec20b7c611077a4044154822d2375031e063858a82d30dcc00a925c810b1b2447e407d859a024418d8ff902de0e340488085067e0d241298261049e) (ReplayFast.packedGroup 6 0x51409481511d6207ac17387150dbe03740a1850502b237e420181a9090a49c430a415188ca3ab437186271189051635086a31d621194756408582a2051405482ab000e0d2c1a48039010a0104004903303fa239a042c2e101090546054834b06923b0c0a2cbc1000e0d2c1a482a30c9e1afc19540a986920d2c00381450152054430d8337066609840c981b580aa1b020c9c901063e227a054c0a90326239a054c2ab1efa3d4c8da8957015206d20c9c2ab01760dcc83d8e09002202540c08cda80730aac1a58349067e00e447341458566012c155834b0692064c142814510be40cc4734193800e0d2c0a8861b066623f4364804082a30ca419980908097012c0a2c11101c7001c7c5404b86920d2c11182ab009607941a4834b1a9a001c05d92ab1aca1a8c02a81290a9a35a2025c3490696088c1558349009646d47be404b86923d4c4ab813a80730d2c0f2400781760d2c1a4819b01c6001c074804b00b215dc0a291b50d9e3df401c837302a2074c0ae819304470af41118d3f056a341a111c2b3056234020e9c349069602ec0718007009605143678059236a3df42bb803906e605440d483210646098445041a986e2118a0a8c05911ce05440c9c533107505462a78ee680730c24185843504fe00e483d8394828b074c02585770aea01640cd80e301d2001c2a3834b069205447718ee71d863554772839f179e116c35184b70eba1c6443381451d0e3854819837311ce0b947504151809601640cd80e301d2001c05d826102761aa429a8135081e41bc1f1410788ca0bec2c0404b8096066c13283c50b02119454e404b8326012c08383490e26066c07180e9000e0d2c1a481a902a1064e0cd80e301d20d2c0c985ef0be2183c11541fd87b241ea0c9c1071fdd012e1a4857d236a064c13f804b01761b3c20c4193869202ec36783070bfa1062083c1fd045a173c05d81fd03361bbc111857b0afa038c0748007069212040c9911506e63dcc184813b0352041c77441938902001c7a980bb03fa066c37782230af615f407180e906960d2424d828311ce101c4d48995120e0ce40c9841e850702ec0fe819b0dde15f41a481d30d9e106a0e9c0e3035309844514199861209fc83d4151827600247618eeb0d420102004c2830f25001e254819b01c603a400380bb06960d240a88261009e0994944925d222e41bc00980110786002445181d305a63ddc8cc82d5024645fc32a829d033201041ac8def1a2a0a1c7044007a1ca17cc1a48279061246d40cd834b04ca001c257938705a90546254819b01c603a405d834b06920984027826521ba102c02c857b03522da44518bd116ee306c35b86a302a106a602c83c501d204d45408515114612bc0d481d30b9e44ac15d41a9826a03a416982d50352191c37785af0575102e86e82650336013c13084a901c603a41a583491146103c540840b095f415434b92fc88170f1409a84bf150203a420581d30b9e44ac1c190590575102e16982d515b6032c32d8531081506960d281508577066415d440f881e23ca254c0e306960d240fa84a904c2263a254c0e306960d2434c869726ee0b4c8cc83d9802e09842ab429187b22f440c68185195902c614880b102b231ac5f781891821038e0cd834b04c2099421380e2894b0364355828b092112061a48712872b10445554359824e04944f44331882e2aaa15dc04109020aec3c992eb066223044e68f4f13e9064e35b81079dca3b8c6aa8ee11dbe041c0c9835907290f4e1e98dc31c3a05f477443d387a6207470a40e384ea038c00b8a2504ed0b6e30782db219d105e8b0841689471a8c91a4417882e090224cc11b259d01167e48044882f105c246c0af245e4562231ceaf06e2372415a8ece889b31a40a38ee688931aac273864d0515111663981471df110ee1db86e8882f0ea44798861028e30121edcd0b028230521d4cd1d075230921d6c07b01ae0ea60ac88f285fb0ea417e91f087470eb41b7427784ee010a1bcc5a308f10da6178908100850d3653d812885fb1a5426142c58afa4aba111c1fd04450b066b48d1f02fa3432148cee91b760624671426b84d60a440b981771822458464b42918f764584635426b9cca364c617818922c232fa12bced103123372113cd171842056470a42219a0e050460841cd895e06be0d7818302fe325a0d7ccaf031236120c9c8811dbd009e0138a488217107402c804c81b70b1421d40878afa0faa007c00f0b32021c02a8a22810f16640078a23257e01640434027804e276c4b18603125e081c19685010365009e4b1800f004e234c28093af0625009e356800f04160ae2007c00f04ae1724294400f84ae09ac33884c908222efc0c98a0b106620bc463844701b6181c0d78127001e414c46f8291004e1e943d187a70a5607ac2f486f70e721b9c17e846302c2042c5f441938c0a064c22383690999064e428884d11a601fc0d781270b421a1c3d281930e7a1bdc1ed82270442080c0e6425784d6095c03084fd0626234c309867104c20c8409383a50a463ffc522425784d60b0412b84fb0626268c463425785820d3412b8a28869b0b0450f84f1088e09ac33887448627111485642c1888e09ac1b484f7141a1de43a4867284d725644b1826b0eca0c4a135c9630e7a13e20aac2d320aa0b52048c91b02aa0de4488834d1226)))) (q (q (q (ReplayFast.packedGroup 6 0x1d41ab420984220072071c429085e038a0fdc51b05b1070e13981c30546048415381f708ad070e08d81c308ad07960ff816a838709cc7fa8368823b07ec1e44051823a01420d7c39f084905967e9841082a306bc0c5818d030a323a058ccb50312362a04dce0d0d3e384a035c1d3075205ec1ed4051800e0d1c0a88051251202d492f8ab900d2093c04d806b08d21d32035c6190712059433d813500d60c1a04dc15100a22ae421c925e80a307940a89139068e001c0e1805125524abc16280bd087e10e4104892308ee1b041d1837301360a6c12280b1120a0cdc49741a186f60a4a028c0070c6208c412181ff152a0d841a381c302a244e417a805521ba43540ce8059044a11a420088a30536018402886c50341090e2ba8054846307940038c38813702c404d8bbe83cb469c0a841d79566380a0a8c151189e001c0eb86310e9a0f1488b81f7173d075e0a88c4f000e02d40ff8269091611a41268a9507a202d447784230026311c88b4151868e001c0a891d503860d8418588a3081e0b142d5863082a3001c86e81d702a20d1c0f2832b00aa0f4c37a915707ae2f220f2c1d721ba05441a390fd23aa103c5bb80590521075e87e80071146070e571826925e50546057819f02a243f417683c525e6228a0a8c2ed015e067c00383c50c622a5412683d123aa103a045c9f71d0a0a24763406d81be02d410586ad02a2022c03683b282a3082c0a8830d04fe456c1bf415181be02d4105924702a207e492f874d210d054606f80b50416491c0eb925f251a02ec19e9033259a186c0f28017025a070c0a882ad03360f84112415186e6151c7b585190a8e02a40a8817483cb037c1058069077204ca0ebd28d023a0d1c0fb907105e9019e06f80b50416075c3c38067255225c20ebc0df03ae4aa431841d783f2090a0bacdd71d660ad476e414d9d9236c40c48cda81bf082c9c54083a09e20ac02e88e080e34c6444d8c7b02e605d2027c61107fd00b603a807104c20994003802d0236013c23383af076e2de404180392615020e03a800704c201c40169245048101d6038826104ca099c003807500ee162c3128439087e49bc1e281d70912020c06f814c83af001c016414d86a2090409b82308107001c03a807700e2162c21c826124de47b4120407580e2001c2c28555055901c6003829d04c201d403892b1026e053426f8083248a48240f28345151a075c09481d90212095414b41e5800e0a740388083248a01d41568265000e042423e80ba810701c40a684df000e098414e92b3159204dc9588625052e079412a808283cb21240f2414d80ea1462038c007053a01c41be9209000e0a7403880fb04c22eec20941398722053409c82c280e301d4133809500e2147c16b851880eb001c14e826707d6048c03a82ab055e0df48b0809516fe0b8a157c26104ce48245c5926d08250aae003829d2562044a03ac00707d6048c2bc829d04c201d495992b1248a020a089c137057e085c28e407580ea044a14ec05900ed0a3e9668f5f06ad0a0e2228e32848b02c405d86f10489095e5d48a5284a7006c2c3423982de4332117c2af271e1a6a115c6c5008108960cd819d000e122c318422389ae00f20d0c9d911a201040d08a46841315dc02a42039d4a3aec1238ce483fb09bc103861d039616e41cb8fe483eb0d0c05d41eb8d560fd20c7c0a5031d024e354809283cb04dc1ce41d3882e292a0e4c48705f9012602482ea836b1aa41c641a98af2021a05dc0bb069d066609b8364832700441934145845e0efa071c51f05b102ee0038350807318441fd40078176001c1a481b501c6099401c800706960d24054808521fa09e40888adb20aa0b540278383270d038e01c800701c60cac86e82091211038e13080bb000e0d2c1a48253032605145e18b5101ba09b41018311065a411c76187211f3a1bdc3d480e30d8e2edc3058675044a13bc283807b219a28a20c9c0bb000e0d240da41518d921ec20a2c12915ee4ea41968ec301c71a843518eeb08ca3b9206ec6c7047102ee00380bb069603749d28b3081bb00e400380bb06960d2405486bf0c9e4e9415140a9851e2b3c4dc409b864211ca042d1b507f9012e18d8323115900e601c811701c500e61a48039236a0aac7be80390696012c054861b06920aac042834b11ce026c6d98349000e02ec1a586cf00aa095a04dc28500821a843518145056a371c2328dcc810b0dcc0cc4039810a02a4155800706960d2401c8ec30136255c7a98e9b039609842a186bf222a193c6d982a301da2bdc3648a62813702a41a5834900723b0c04282ab01363d4c74d81cb04c2001c3a8834d06322d4204dc0a906960d2401c8ec30556001c06e9115013636cc09480ed0d8a296a06ec26504c20d2c34a88a301b2079414f82750b86169c3fa409b8556445489387f68073021405482ab000e0d2c1a48253013600e406e826f208e1c8437f819302a207248198f910012187c5e1896e82a302ec0a84193855602ec4ab8f5302a32c5447340dd855603744ab8f53201e1d4206ec2ab0176054400481f5206603720a8c9510d8e255206ec2ab11ce3a840889115039600ec1c1875081370214054804b0556001c1a58349063605440f2833f05460a7c04d864f01ba36940e5875104c2170c2e681c682a30a144a886c912a503761428105056a) (ReplayFast.packedGroup 6 0x1a4c53189e1134e07f401685c90f59014e49981b313c2043c3fb404d80a6013427484350035013602986ad009a147c02e83150571017609485410fed014e5198511078e1ab4499812d017204bc02984e108a20cbc0e782cb1776084c17c805d11b6183c03f8c6d14bd014e250812d078e47a427280550e6a0b649c790332516469c0038053068e186a097c0b90d5a147c26d8a2305962eec119901708520b6a05cc3c70a6602e4272801b234e085a05cc12f09ba14cc2178497017224ec04a413f8a022622070c06301c1043e19e8713067a1b0402a833d1ef201d461f800700c5030e061800714e6043c96e82730d9201d461f8a691ef20c3411283470c36010c50c8b0308f1030e08780c3136227ac18d813f068e04d404c83291c2904fe08780c303e9043e49c810f00a225ac05d8a730b920c9419d89b10d9204fc5348a710ba2173c116410f92d60c8400389eb013224e49c28f9d0f5216848088a1a81870ba405d833b13d6043c47283250bc6030a087c2e9021e4a344f5893902d629a40d6874704c218c421f822c835b24e494689eb05d217840d68271208229b42e492e7087a1dc2039c09500e610520d1ceff1c72051c63b416da48a07ea02fd15923ea017c13b4167831206e203ec07d0c5d02de51f80b702da068a05bcc1702ce309a032c065016e3c1422d8d62816f117422c8d6680cb2954785401d80ca18f405b830f07960f3413f801c849f055c12f80fe849b06dc07b824d022e4bcc01d8528849b098423a424b823e10ea045c08b0f09091604c86c506b103ae20b80ea843f1004014421984320e4c45980490a0222c210cc8b704321b1445c421984323ed41c9853b1165086602588ad072622cc45b802d0cc2430445786090d661e747a487e311290406080821f1892086461e421f843e087473c41019d0e3ae410d8c58808f00c408080468487129c255420983ba41ba0ebc63d04120c3a0afc15f03ad06ce18d816b03661b2417b850b04860adc09280830ef626ba121c31b0a163fdc39186e704de05ac2a3820705ee065c092846102c6090c041d36d0a821a3c0414243826a00b41c583ac836743740b5c50b0d921b1c19681b3048605ac514878d06ce23dc33486171505090e301860b1506185c47b41b3865a1b24363820717862ed413681b304c6182447b92bf1451021e317914f010d08fe17480ba820f161c2c08a9516f2047c08341ab87aa315c76b41238a5e14b412b405da4b60dbc1af805d1665034e978910c807b005c00880d30079044e114804881e307bc044c00700d9012629880f1038e0224298849b009207bc05d8f35000e06740cd824d035218c2024d36900920d0a078c0890a62112c7bd84ed03520fac2f880070c5d0126298841d1e6a14c404481c709360fac00381a90c620eac61f80f1070a0122078c531224a126c0cd819d086e1ba43fd81aa81133cd42bd80f10352022425d84b9024610dc90c835681e3403429883f30976112c0788123093a1b3421381130bb601bc005833481e318fc25d84b908961aac09180f11fa615ec0ea40f18be22a543ca80f1255207fc7ef41cd82e627920e3c373245207ba0e0c1c109b2071a01dc3b5017a00ea05cc4e90b06469c24b400d817207340068cb6846b05fc0c18c9e846333840bd8db8845f08fc4014013a4ba445c009908b055103e692680f701f1088e23f809683f70d7401f41ed8a12141403041c38dda003c47241a382e630220d0c3c707d1020e7fc83c717360fcc041849706b619020b5c02d2021057e5598df3049632a2095c1a303da4ddc86b81c0823b04742268e24823b047462c814b184104760af8bae81c7038c09589b281c704744d2900d01c626fa08ec11d02571b244de411d936626f4330811d135a038c4df91770c9a42c44c686090a6a1b04192833d12160d9c4be411d9336038c4df86a90a5604ac15f898d0c123c7408e87648257038c29d89be823b3ed4832897d137604ac48540e38d8a26f2031c08900ea031c031897f0559018e03a8089005a30fc139830d018e1ab415681a10211016e031805b0ffa00ec22f816a811300b41398075187e0c343188a9501b21ab492282a324c608d41f2841480eb03640448075038609cc9c780f9023a3efc07182a3054e0bcc17881db03f60b641189313061a456c2fe81c1044608bc1ba90d6846320ac95684db07d907ee0038347030f0d847bc40e3811201d40e18433085e10b40c3803b022e038a0c3c273030d04760448075038604742198429085a07ec10789cf0c35083e17982f10075061e8438368823b01d404480bf038609cc21f81db03de186c0218007045a066c0fc895f228a0c3205fc42f0a890226139833d01761d7c8d682f3085a00ea03ac43304e60224186807505e20da4966861a80eb01d41398089061a43947f981c3078a00ec1d3849b255e01da044c07504e603642fe82110416083c0c38089017e04741ba803b03820d8c02182a7003a0d1406290a8811309cc2f980750486167404480bd068e08c401d408984e601d42f980d90112090c2ce8695049e016c122424f8d5a082c1df82730be61674182847b12be0d5c91d824f054a0a9a127c29905c50916139807506d200ea121c07504860f149578352848701d402d914b033e076c05d42318be6010c0fc862a80eb070c179861b022e)) (q (ReplayFast.packedGroup 6 0x40c00f802f020a0fac0d48121005a2a7c31881ff243202b41be82c901f5041600f805a800714840014103803e040c1714003803e000c082802f1cba016402a4105805e007c0cb810305c6458409c80590559040e017801f00061bd488d810307d60152017c01f000609040ab86f522c204ba00fc007000604a40918051003e00bc0c181891c1238046c181e7013a1bd40888d15058a00840828e170aa210941cf81271c31007e0018129003e048c0838cad02fe325408882c5187104b66768185196504a608380031c3a007c09184ef020e0144001812519d23b24017817b1b861bd40888bd11abe001c16280b50042041475f8aff1dee09640cf81e71df618c411286a3073e17244fa80410626096a00fc01f020e000c8b080af891a2f4200fc007024602bc12c805100064584246801f18362da45e4854d0d4604340f38129008215f461f8631044a2fdc9c580ab035e2d4c5f987c88247041c0918107025a04c62178580825b041c01e4127820e048e007803c8233386c70c86a30051041e02a800300b2041c8fa840e820f067400380590aee268c1128a950c62023c92e9373007100ae6d88e0902f6336a001c8a30006268c02a40038056228c30989a300062c0461b82dd09ea148c71c8b290a360f9c80b402b9146184c4d181070d524bcc294842d086601dc02d81ff047600aa083c8a313462c0447a852700aa039c61b839081cf039c0838a5701ea0df407d868300b5041e07380f506fa00b40f7849d0925039601690c081c707b494040d39b5e381c0bd8cd881a3062c0b340c98d6a048a062c02d0fe1016e01683568077016c01d40c3865605ac06e40b79662186c1a1408196a223aa03cd1910c6900fe217816f01a630e201ec03d1f7a421c3d59209007e01e415685510a9a2d2a03cc03d0222067c0578fbd210e1eac0d381de807f00f49048fbd210e1eac59082ad0806158c59a403d800e00f41a38079007e146428f86450ca6196c32681bb08a6107414582a3016e03141508081018503160038c3f06f5030e4518bd0816f01e454881df007e191401e83470c9a0ab428c841d0ca60a2c32d82a308a606ec28f8007016e0fe405a820904b902de04088a30a9a306a01ec03d00f33dac03c40a59886359c0a18e2480f3105c03f403d9522146420e803f0c8a194c326836b03be147c1e0803d0376001c03c80a5017a02d404083d307ee22ea052d3c1017502060ee877280f302bc30886530475015e8b0810300020b8a013cd7d1812086c6bf4001891a4584000824100de031409892b101be20ac2c3802700c62a9a000c48d000201bc06281310232018c7af4001891a48248b0800101861234068916102da04f458982ac800312348b080c9107a02dc0a98de722c212340a9887100f200041f582ac800302940a99161023606c402b801903923794237818f1bc63e3c1e784210e861d0439486dd24b20004040821d005a039205bd209016d0326246920922c2030e0a380b680f3123403c408b877a4b348ac80c9208501e690491610e2e4b4c82740678a4e2efa002c27b002e1a6400281f080bf02bc9179198802b02bc04a80150022075c13c907a804f01e4096400f83be009c00785750af615fc79a8135082e069c03f40278aea15ec2bf8007023e041c54f8631187e08b426181f902ca3d5c013400f83be07ec0248127001d009e0838225080205a401c400f800e019c0e780270c3615fc2bd8575033a077c0fd8049001e18c40fa8beb04961d3c3568d791dba3a4c14382250bb60c040ba82190116237c4a34027801e077c0fd8049097208b40038067033a15d42bd857f039e047c92289a100be10440d1400f83be07ec02484b9045a06742ba857b0afe073c00791592412491402f80110822025403f400f83be07ec02484b9045a001c03385750af615fc0e7861b0c6208942e881f517d6186c3a7802701c6022c296800e81172eac06140278c36009c061822b01164bdc20840278a5a003c013897303861634541860b024e111c340844283f7077c003819d0afe073c08f833b04f21a6416a843b0c6107d60ce811f076e1ba411681f904f9077e003811f153e130a0e7c403000e06740288a9f041d072e64a8da3048e36b20dcc02d0336125431841ad8c360d1c8544199819e46620b1c0490896085c0f58f310d3201bc30785db0331058605d805106a5019e2ba8066825f218c5838ac0825b0bfc73885691e2d049e2888501068102e692d869909360ebc53a40b18c620de431740a190864c8c03d407f955e08d4058407b80f637ac66281831ce101ee53f8a9680bb0cdc388404783be011a029c53700a90136029812900ba1484026871320ca1af41928a630cf2043c34989e1134e0c6c1ef87210dfe24cc103861d03964a640c48250809b0174029812914ca048c02681eb13c224cc5198601058d0176029812900ba0c8c4d188da80bb014c094805d0322006c03d894914a101ee03d89e10a0243ac499407b80ba0644029812900361ab4031866d009a294409383a504720be202ec05d00a604a421780a1005a1e2461c8253152a18c446d8ab5015e066c20a87fb07e1017602e8a6512660ce4029812900b210bc2998a510a02049c26886e50f3a058c0b086d300f6035c52f822501fd017602981290a7624cc02981290e260c9435e9065021e) (ReplayFast.packedGroup 6 0x41ec066803b061900ce010800124120124001802581ee028a010c001002e00f438980210006091408980f88043000490480170092005400680890422082c0a0925d17ea0604635400da682024a000c017000200348b080210092050424682c08043305c0be8c6a8003005c0008dc302f633a48b080af009100060248347000e00f40108017000208c406981e70d4604340198547028e050c0a5807f035201140bd803517ea323401283dd19e501160198ca1182e374c686809d073e0f746e78025084900d60f3810d02f633d41cf80ab096a03b450e4001802e051c02b9161002e050c0008c068043005c024803d001e00846ea817b1df633dc8b0814718e90086904803d0092003c59a4017806a008400b800d091a012201bc42f01ca250201ac021002e00348b082270042005c0069161006a062c6048cfd02b20f4a01ac021002e00348b08c270582056470e40178092008400b8003006a00f40228092806b008400b800304f20c2200bd20901ee012402b9209035a036401a803d0042445483d828d0d2a41ec00b8713000e0cfc8df815f02764244048403580ae482401b803d004201240ce800f002a000c06c80f901ee41ec00880cd0326011c01a81a91281011e0248007007a003c0ca8078806f0084227803d0006044c0dd8049033a03e400684e9035206e403940218092001c01e83470042107400180d909221294224864d03522a543e54021807a012401080370c9e000c1868045800e00ee2178c3e806f00843278049068e001c01e819b001e45b402381a9007610e41e28795036e00dc88b8e0f0136087a01bc03d008e01241a3800f03360084327803b087206a41519209008a01fc01b8028808b00843278049068e0a8c023807b03ce015c02280011c39011601e81a900ae48241408049001e151c20b80011c32360c08686a308d61444022407b80ae482402480071c0e38046bf8189000232a202fc6a303b1011e0108049068e45b4003803d033a066c3188a950ff61052010c049068e015c01080d90d7a0a2c05b4021807a01241a380070336003c00180e9067a008c0108d1b1c1a3864142822b177d00860248347000e000c011833b067a017c01e819b01d206a4007854700f6385c7008e091a2a011c055810d0d46079c0108891035d01ee0248347000e000c011833b067a017c01e819b01d206a40078bbf0102011c7038dff00f63442040ce311a32382c03dc52d050a0c8c4524047a2b602ac1cf8c3f0c620c3482b8beb04fe41ec89280c91a3e36346fe8e1110720084023405f809200f4007813080af012401e85ef0d56015c02f800f005a0d1c5918b170d4618bc21c808700522c9a02fc6ab0d521ab412240578d5a1aac354805717662ca404c81250672024202bc6ad0d561aa412286ad00061aa432a86530c92012401e8b1d031606345778aad001e2c8c02b8b1702760b548af805f03d206942df86a51659015e35486ad05d204ea024c07b007a0124500805680f701242f7802d010e00f202bc6ab082214745444049807a07bc02b837d007a028403d8081211e012450084108103015c07d837d01020cec00140a1807a06a402b80fb06fa020405080028103045406c8081014e0c02050c057005a0df405081d0814f0b441cd405781ea482402b40a18c8e09e4180403d807a028428c80d5082e01ea051c347067d028605083c709da112c36583ef01f2000a050c03d06fa1aac02b408d88122a52044cd691a3e0604646401f803e034464b81771b2500360a8800c8107020c3dd406d80da148401680df22c20224946820b00b602341be830d04fe412a046d28d011a022402d878b00da148401680df22c2082c923904d03ee49ac0b880f10a9a0ab2044c06d0a420222049c373225e41ea036c02d011a4a3408789a300aa01b406f9161277a40cc0498cc71c92390c123832a8127065c156408d811a184c06d408da626023430d8a19160502361058f79068e018a041c36d157d020606c822306010066001802d0c26020c00c8c4f053e0a8c32a81450c5d00660418003005a184c8368081210e3ef48f1876f0bf608340de92f3017a083c23682a30032193c29482010bad020e0168117255e4bc2040c24d0bc101a6309802d00b6076c3174031881a0202011c06d00b5000e01182ad0046000c06180830269008e0118003234e085c09a4023804600be01683528047000c09a8023005e09247af805a805f00c40018137026a008c2718237005d00c6011802d005e01548608b9e805f000c034808d004600b48608054804700b4001813700b64c8c011863112be08bc8f188a310562a32011c0230006016c9918137005e2a340598816805f008c0cb802d0006016c9918f5f026e228c017807102ba05640509317255a4bc2011c02d0006016c9918f5f015a2a0409a813701ce008c0178a8d00e22c040ac814f20524c5c0498b9f0b620752011c02d0006016c99180e71ebe2a0409b88a317d62774546802322c203fc40f8bfb006205cc6168d291c7a21b405180fd03c2096c0598e57187e0e7c1cc8e591caa048490c80a701724b3a059c6210165039e001805b1ebe02b409a86310f2a13940d482ac815b04d409b86450c9a1374127409580de1c6c04a402f8c2602cc979401f81a205e40c68c90800702b400f800301ce146401740ad8006))) (q (q (ReplayFast.packedGroup 6 0x402a801b187d0026004802d0be6120c0004009805a17cc0038021010e055a003c0070012001c000801d0539001e01180191516008c00c800701ca02d43c4808e8047006401080010a6e008c0128027005a2a540638063093200e42a54027800a1ecc00c8021004a48c404f802b0685009603680690005008e00085370056001421c926f018201b41a1402180ee000200cd0cd0032038c00c80050f6603ac00ec00f0021006600287b3003200ac00280eb0662003c1a14019805a000429b802b000a1ecc12085770aea002c00c803300521e247ff860f004600143d9801d0d460082011cc1302923622010cd810292303200ecc3f000a1ecc0288455068e0a54186811d048a0cdc0138760803701d40084019800a00cc076851305f1005e62180a50296057468b4005802e00149c78010802f00149c7801700260ba42bb800701ee045c2f082710c6207941128789038100160028002802f0ba402d4013801600d2008c2ad005a404400680dd002200b400d80a9002e1694018801906a50046006801b0685003600e8077005a003400d800301b204d47de9087036a006400880bb00261aec1de93a5022e2a2c05e843700fa08f40f986110b8e146c2ee88cf0046008401240138006007403b80110032421c00681350d520a7c13a8013018a2da4954851901aa103c010c05f050500468438fbd005a00441a3868f059a08f200ec00d0069006e86e800305d2006c01880190e8d006e15680dd0036000c0008135042a0c5c00082290fee1494174802d04e2016c02191a7065604ac31b401b855a037400182e9005a09c403b82a30086064400c80d7077a4e94195812b006202f42388125062e080c391855d1231005e20687f8802b001c808400f809a0d1c00a8651001e005c89c8000802f003c01680170036469c61c401b801e000200bc00f000201b4944804d234e00141b98347002a1944007802d021e006c0cd801700620fc436d831d2262062442f814c803710bc9574015801e01b40268347021e00540cd800b00024b648a280b7084e071200ac015022e003c8a28000802b003c000804d000a40cc087806d006202a41958347016e005c00a800f009a0d1c01680051e8a10742028373063a053431b81cb056a06246684015a10e4b640df400f801e01341a380150ca20154005803a802b01340078303021e006c00a805480370134007830300da00b40878577044a18c400a9174801f01b4016915b001e006c2bb80b0803701341a3802d00aa09cc30d830d022e4abc61f400f809a0d1c3288053009a00b40029115068e194403691f500aa01640859011222e1044035400980b20002002d38f000a000402a8005000210c419d810f0a6e016400e802d017e30fa002c009271e0cec002800f00a2421c042401780822f0c601400f867602ec0168009271e001402a833b002e458402b826b251a043c7af80ef0776073401889f32342183c04a400580124e3c19d800f00a20bbc1768f5f005a0f140028017053a14dc0244005867601bc8b080ff00b2002c09980050035003e19d8045251a4e3c004833b05a646f42a38057000e4a2489c819b001e06742178631152a1ba41d8838f009e002c28e8411004201940f18f0b108a128a004d28d271e0cec13c80610222032c0288155237a44e4944800700ae043c872810100124504455800b00aa229c29386f880c3482419d928d00ae2b7c1674057864a013601680bb06a6061c0b0401580ea00b40318c3f061a4b3400a8f788093162c9318630808f15dc02c804701fe10e440140478aee110421f805b041e3d7a022c02d06a900f60369286807700b401580030d5a0c1415c8537017e01646ed878925ea0a3c07f819d234e06e4247400b842e10bc01d85330016469c16f400b82c6127c21785330016470c08f8586801700ec26e821700de127c21786ab03d6058c30789250bb600b43188a610b7a0e1c0058204807714cc0004037826a012201ac135000100ae087802a8067144c09f402b801a04d429d80008047008c015802902321a8c0a48c5e8043353c01040259b6e337c0bd8e0e8047370470d817b19cd00860d58060801b00348bb864f021e14d4389802103360d1c00083a1000500860068535005a419480681ef153e2494217823c803f4c5c447817302ee2f8a006c54125222e1c00686c0802f007c041400da6d20ab400b8021004610ac35e864f001a0424415815b095a1b240d98243009900361a392cd0019008e35486bd005a193427285fd152a06843ca4021a6d20e042604017a6d21282008c3470d7d003615180028003005c000817f0306015c024803d000e00340088c95028e00fc5f14011801a012400b8001030a05fc8b08011083a0ddc04580030c9a088435e8015868e02da008c049007a003c01b400d807a01240038001002e015c90480110e26003406c90a9002a023401080990192008c04b907b008e03340c981a90829008e0cd80cf047e03ca010c049007a0ddc0898198802b00449048017000206140c18c850286338a006c03d00220124003800f002e00040c281830006014420e8015001a04b466e85f30d46021c860802919dd0046904803d0092001c00b800103060d1c0128003083a008c19d907b0022033492e830d0be6021c860841103a50006024803d0002001c01080330676) (ReplayFast.packedGroup 3 0xdc00083eb035200140318007256218c490c805a800f000c02c80050002071c09b83eb248a01c45468159003e00b401f4003805e00141a180030002038408d81ef008e031a001c00300020014016835700c603fc3c5803c800700b40008013008e18c4063853724c600141a18044800300040048003262600640158007000a01641a1813b002d002600480030ece001400a800d0685005600480030ece0054006c02b00190056000801500b2006200ac0150012000c3b38007000a103c00b805d0095006600480030ece004200ac019002a445a00cc001000e0062001c007000600040078019853a055a004c02d0012)) (q (ReplayFast.packedGroup 1 0x43c0014005801e0006000813500160042001c06d0002018c001800500aa016c016828f0f1641348278003151a2a9c0338bbb103d000e001800b00b2) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27495 : (runProg 6 (evenMask 217) (s27495,get4 s27495 0) p27495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h94 h96 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27495 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4314,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5664 u106 106),Z1023,Z1023⟩,⟨Z1974,Z6739,Z1974,Z1974⟩,⟨Z2753,(R Z7333 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z251,Z4691,Z251,Z251⟩,⟨Z1288,Z5856,Z1288,Z1288⟩,⟨Z2220,Z6888,Z2220,Z2220⟩,⟨(R u57 Z3003 57),Z7513,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5207 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),Z6210,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7040,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3543,(R Z7764 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z719 15),(R Z5428 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z1797 103),(R Z6494 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2501 u128 128),Z7177,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4412 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1097,(R Z5695 u124 124),Z1097,Z1097⟩,⟨(R Z2052 u39 39),Z6770,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2897 120),Z7364,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z345 4),Z5073,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1336 u94 94),Z6010,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2240,Z6914,Z2240,Z2240⟩,⟨(R u64 Z3070 64),(R Z7588 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5249 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z6270,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2401,Z7068,Z2401,Z2401⟩,Z3594⟩,⟨⟨(R u1 Z814 1),(R Z5472 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z6554 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2585,Z7216,Z2585,Z2585⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4564 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1127 u94 94),(R Z5769 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2076 120),Z6803,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2931 121),Z7412,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5112 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,Z6082,Z1364,Z1364⟩,⟨(R (R Z2291 u106 106) u124 124),Z6940,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3261 u119 119) u128 128),Z7656,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),(R Z5302 u87 87),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1592,Z6330,Z1592,Z1592⟩,⟨(R u103 Z2441 103),Z7102,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3690⟩,⟨⟨Z913,(R Z5500 u124 124),Z913,Z913⟩,⟨(R u117 Z1905 117),Z6630,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2660 u119 119),(R Z7253 u94 94),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z4164⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4638 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5806,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2157,(R Z6844 u94 94),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7454,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z487 u78 78),Z5166,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1398,Z6150,Z1398,Z1398⟩,⟨Z2334,Z6989,Z2334,Z2334⟩,⟨Z3422,(R Z7734 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z5379 u106 106) u124 124),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u65 Z1700 65),(R Z6410 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2470 64),(R Z7135 u94 94),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3735⟩,⟨⟨(R u4 Z982 4),(R Z5556 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,Z6713,Z1952,Z1952⟩,⟨(R u53 Z2728 53),Z7298,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4228 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4342,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2007 103),Z6748,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7343 u94 94),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z275 u78 78),Z4706,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1305,Z5958,Z1305,Z1305⟩,⟨Z2224,Z6896,Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R Z7525 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5215 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),Z6224,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u14 Z2363 14),Z7047,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3568,Z7778,Z3568,Z3568⟩⟩,⟨⟨(R u15 Z723 15),Z5446,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1805,Z6514,Z1805,Z1805⟩,⟨(R Z2505 u128 128),Z7183,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4491,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1102,(R Z5706 u124 124),Z1102,Z1102⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6781,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7373,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5085 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1340 u94 94),Z6030,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2245,Z6920,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7594 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5269 u87 87) u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u15 Z1565 15),Z6284,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2413,(R Z7072 u94 94),Z2413,Z2413⟩,Z3620⟩,⟨⟨(R u65 Z849 65),Z5480,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z6570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2607,Z7223,Z2607,Z2607⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4578 u106 106) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5778 u106 106),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z7431,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5148 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z6102,Z1373,Z1373⟩,⟨Z2295,Z6944,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7694 u94 94),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u14 Z661 14),Z5320,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1640 96),Z6342,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2457 64),Z7114,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3710⟩,⟨⟨Z917,Z5523,Z917,Z917⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6646,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2666,Z7261,Z2666,Z2666⟩,(R Z4179 u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4652,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z5822,Z1235,Z1235⟩,⟨Z2194,Z6852,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7475,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5175 u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1421 96),Z6158,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2345,(R Z6998 u94 94),Z2345,Z2345⟩,⟨Z3458,(R Z7738 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z707 15),(R Z5394 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1729,Z6426,Z1729,Z1729⟩,⟨(R u64 Z2474 64),Z7142,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3741⟩,⟨⟨(R u4 Z989 4),(R Z5563 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,Z6718,Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z7302,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4244 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4358 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z5675,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2016 103),Z6755,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7350,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z281,(R Z4727 u124 124),Z281,Z281⟩,⟨Z1314,Z5974,Z1314,Z1314⟩,⟨Z2230,Z6902,Z2230,Z2230⟩,⟨(R u121 Z3037 121),Z7535,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5223 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z6242,Z1505,Z1505⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7056,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3577,Z7797,Z3577,Z3577⟩⟩,⟨⟨Z758,(R Z5451 u124 124),Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z6534 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7192 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4510,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R Z5756 u106 106),Z1114,Z1114⟩,⟨(R u103 Z2065 103),Z6787,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R u120 (R Z2910 u119 119) 120) u128 128),Z7385,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z5094,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z6046,Z1346,Z1346⟩,⟨Z2264,Z6926,Z2264,Z2264⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7603,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5278 u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1569 15),Z6298,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2428,Z7078,Z2428,Z2428⟩,Z3644⟩,⟨⟨Z888,Z5487,Z888,Z888⟩,⟨(R u68 Z1860 68),Z6585,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2611,(R Z7238 u94 94),Z2611,Z2611⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4587 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R Z5793 u124 124),Z1155,Z1155⟩,⟨(R u121 Z2126 121),Z6831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z7441,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5154 u106 106) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z6118,Z1386,Z1386⟩,⟨(R Z2319 u61 61),(R Z6961 u94 94),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3339,Z7702,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z665 14),Z5333,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6366,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z7123,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3718⟩,⟨⟨(R Z964 u87 87),(R Z5542 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1935,Z6666,Z1935,Z1935⟩,⟨(R u120 Z2699 120),Z7275,(R u120 Z2699 120),(R u120 Z2699 120)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4670,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1265 121),Z5831,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6869,Z2210,Z2210⟩,⟨(R u57 Z2955 57),Z7483,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z535,Z5182,Z535,Z535⟩,⟨(R u96 Z1431 96),Z6174,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2349,Z7006,Z2349,Z2349⟩,⟨Z3505,(R Z7749 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z711 15),(R Z5405 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1761,Z6450,Z1761,Z1761⟩,⟨Z2484,Z7159,Z2484,Z2484⟩,Z3775⟩,⟨⟨(R u68 Z1004 68),(R Z5569 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z6725,Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z7317,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4394,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R Z5684 u124 124),Z1087,Z1087⟩,⟨(R (R u103 Z2027 103) u119 119),Z6764,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u117 Z2789 117),(R Z7357 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5065 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R Z5990 u94 94),Z1328,Z1328⟩,⟨Z2236,Z6910,Z2236,Z2236⟩,⟨(R u121 Z3041 121),(R Z7578 u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5229 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u62 Z1509 62),(R Z6254 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7062,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3586,Z7843,Z3586,Z3586⟩⟩,⟨⟨(R u14 Z773 14),(R Z5466 u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1831 4),(R Z6546 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,Z7199,Z2560,Z2560⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5763 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 Z2070 120),Z6791,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2922 57),Z7392,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),Z5101,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1353,(R Z6062 u94 94),Z1353,Z1353⟩,⟨Z2273,Z6933,Z2273,Z2273⟩,⟨(R Z3237 u61 61),(R Z7643 u94 94),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u14 Z653 14),(R Z5291 u87 87),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u15 Z1573 15),(R Z6312 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2433,Z7091,Z2433,Z2433⟩,Z3651⟩,⟨⟨Z903,Z5493,Z903,Z903⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,⟨Z2635,Z7245,Z2635,Z2635⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4604,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5799 u124 124),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2147,(R Z6839 u94 94),Z2147,Z2147⟩,⟨(R u121 Z2943 121),(R Z7448 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z453 14),Z5159,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1391,Z6134,Z1391,Z1391⟩,⟨Z2323,Z6979,Z2323,Z2323⟩,⟨Z3355,Z7719,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z669 14),Z5362,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1663 1),Z6386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),(R Z7131 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3725⟩,⟨⟨(R Z969 u87 87),(R (R Z5548 u106 106) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1945,Z6690,Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z7290,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨Z225,(R Z4682 u124 124),Z225,Z225⟩,⟨(R u121 Z1274 121),(R Z5844 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,Z6879,Z2215,Z2215⟩,⟨Z2999,Z7503,Z2999,Z2999⟩⟩,⟨⟨(R Z545 u79 79),(R Z5193 u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1469 u61 61),Z6190,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2354 62),Z7031,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3534,(R Z7759 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z715 15),(R Z5416 u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨Z2491,Z7167,Z2491,Z2491⟩,Z3782⟩,⟨⟨(R u68 Z1012 68),(R Z5578 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,Z6733,Z1970,Z1970⟩,⟨(R u117 Z2749 117),Z7323,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4302 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5665 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,Z6740,Z1975,Z1975⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7334,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z258,Z4692,Z258,Z258⟩,⟨Z1299,(R Z5861 u124 124),Z1299,Z1299⟩,⟨Z2221,(R Z6891 u94 94),Z2221,Z2221⟩,⟨(R u57 Z3010 57),Z7517,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5208 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,Z6214,Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z7042,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3550,Z7771,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z720 15),Z5430,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1799,Z6498,Z1799,Z1799⟩,⟨Z2502,(R Z7178 u94 94),Z2502,Z2502⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4418,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z5697,Z1098,Z1098⟩,⟨(R (R Z2053 u39 39) u56 56),Z6774,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2898 120),Z7365,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z346 4),Z5074,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1337 u94 94),Z6014,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,Z6915,Z2241,Z2241⟩,⟨(R u64 Z3071 64),(R Z7589 u94 94),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z599,(R (R Z5255 u87 87) u124 124),Z599,Z599⟩,⟨(R u62 (R u14 Z1520 14) 62),Z6276,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u15 Z2405 15),Z7069,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3595⟩,⟨⟨(R u65 Z840 65),Z5474,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z6556 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2599,(R Z7217 u94 94),Z2599,Z2599⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4566 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1128 u94 94),(R (R Z5771 u106 106) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6808 u94 94),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7420,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5114,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,Z6086,Z1367,Z1367⟩,⟨(R (R Z2292 u106 106) u124 124),Z6941,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3263 u119 119),(R Z7688 u94 94),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u14 Z658 14),(R Z5306 u87 87),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6334,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u103 Z2444 103),(R Z7108 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3691⟩,⟨⟨Z914,Z5502,Z914,Z914⟩,⟨(R u117 Z1907 117),Z6634,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2661 u119 119),(R Z7254 u94 94),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4640 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 Z1224 120),(R Z5808 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2159,(R Z6845 u94 94),Z2159,Z2159⟩,⟨(R u57 Z2948 57),Z7457,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5169 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1415 u32 32),Z6153,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2336,(R Z6992 u94 94),Z2336,Z2336⟩,⟨Z3430,(R Z7735 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z676 14),(R Z5381 u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1706,Z6414,Z1706,Z1706⟩,⟨(R u64 Z2471 64),Z7137,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3737⟩,⟨⟨(R u4 Z984 4),Z5558,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z7299,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4230 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4344,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R Z5671 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2008 103),Z6749,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7347,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z276 u78 78),Z4708,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1310,Z5962,Z1310,Z1310⟩,⟨Z2225,Z6897,Z2225,Z2225⟩,⟨(R u57 Z3014 57),(R Z7526 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5216 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),Z6226,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7049,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3572,Z7787,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z724 15),Z5447,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z1808 103),Z6517,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2506 u128 128),Z7184,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4502 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R Z5753 u106 106),Z1103,Z1103⟩,⟨(R u103 Z2061 103),Z6782,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u120 (R Z2907 u119 119) 120) u128 128),Z7379,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z5087,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1341,Z6034,Z1341,Z1341⟩,⟨Z2248,Z6921,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7599,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5270 u87 87) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1566,Z6286,Z1566,Z1566⟩,⟨(R u15 Z2414 15),Z7073,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3633⟩,⟨⟨Z859,Z5481,Z859,Z859⟩,⟨(R u68 Z1854 68),Z6578,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2608,Z7224,Z2608,Z2608⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4580 u106 106) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R Z5782 u106 106),Z1146,Z1146⟩,⟨(R u121 Z2121 121),Z6825,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z7434 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5149 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z6106,Z1374,Z1374⟩,⟨Z2299,Z6947,Z2299,Z2299⟩,⟨Z3331,(R Z7695 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z662 14),(R Z5324 u124 124),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 Z1649 96),Z6350,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,(R Z7118 u94 94),Z2459,Z2459⟩,Z3712⟩,⟨⟨Z935,Z5525,Z935,Z935⟩,⟨(R u117 Z1914 117),Z6654,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z7262,Z2668,Z2668⟩,(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4656,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R Z5825 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6853,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7476,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z493,Z5177,Z493,Z493⟩,⟨Z1422,Z6162,Z1422,Z1422⟩,⟨Z2346,Z7003,Z2346,Z2346⟩,⟨Z3462,(R Z7739 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z708 15),Z5396,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,⟨Z2476,Z7148,Z2476,Z2476⟩,Z3756⟩,⟨⟨(R u4 Z990 4),Z5565,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,Z6719,Z1961,Z1961⟩,⟨(R (R u53 Z2736 53) u61 61),Z7303,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,(R Z4250 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4360 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u87 87),(R Z5677 u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u103 Z2021 103),Z6759,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7351,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4728 u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1316,Z5978,Z1316,Z1316⟩,⟨Z2232,Z6906,Z2232,Z2232⟩,⟨(R u121 Z3038 121),Z7561,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5226 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1506 14),Z6246,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7057,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3579,Z7833,Z3579,Z3579⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5453,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1825 4),(R Z6536 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7193,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4511,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,(R (R Z5758 u106 106) u124 124),Z1115,Z1115⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6788,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u57 Z2914 57),Z7388,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z5095,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,Z6050,Z1347,Z1347⟩,⟨Z2265,Z6927,Z2265,Z2265⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7627,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5282 u87 87) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u15 Z1570 15),Z6302,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2429 103),Z7079,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3645⟩,⟨⟨Z895,Z5488,Z895,Z895⟩,⟨(R u68 Z1862 68),Z6592,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z7239,Z2613,Z2613⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4588 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5795,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),(R Z7444 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5156 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z6122,Z1388,Z1388⟩,⟨(R Z2320 u61 61),Z6967,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3341,Z7706,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z666 14),(R Z5337 u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6370,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2463,Z7124,Z2463,Z2463⟩,Z3719⟩,⟨⟨(R Z966 u87 87),(R Z5543 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1937,Z6674,Z1937,Z1937⟩,⟨(R u120 Z2704 120),Z7280,(R u120 Z2704 120),(R u120 Z2704 120)⟩,(R Z4194 u87 87)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4672,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R Z5836 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6874,Z2212,Z2212⟩,⟨(R u57 Z2956 57),Z7484,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z5184 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1432 96),Z6178,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u62 Z2351 62),Z7013,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3527,(R Z7751 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z712 15),Z5407,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1762 u106 106),(R Z6454 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2485,Z7160,Z2485,Z2485⟩,Z3776⟩,⟨⟨(R u68 Z1006 68),Z5571,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1967,Z6727,Z1967,Z1967⟩,⟨(R u117 Z2741 117),Z7320,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4396,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5686,Z1088,Z1088⟩,⟨(R (R u103 Z2028 103) u119 119),Z6767,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u53 Z2817 53),(R Z7358 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5067 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,Z5998,Z1329,Z1329⟩,⟨Z2237,Z6911,Z2237,Z2237⟩,⟨(R Z3050 u124 124),Z7579,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5232 u87 87) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z6256 u94 94),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7063,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3589⟩,⟨⟨(R u96 Z803 96),(R Z5467 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),(R Z6549 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z7200,Z2576,Z2576⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4561 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z5765 u106 106) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,(R Z6796 u94 94),Z2071,Z2071⟩,⟨(R u57 Z2928 57),Z7400,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),Z5108,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨Z2275,Z6935,Z2275,Z2275⟩,⟨Z3256,(R Z7646 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5295 u87 87) u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1580 96),Z6318,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u103 Z2435 103),Z7096,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3674⟩,⟨⟨Z905,Z5494,Z905,Z905⟩,⟨(R u53 Z1879 53),Z6614,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,(R Z7248 u94 94),Z2639,Z2639⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4610 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5801,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2149,(R Z6840 u94 94),Z2149,Z2149⟩,⟨(R u121 Z2944 121),(R Z7449 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5162 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1392,Z6138,Z1392,Z1392⟩,⟨Z2325,(R Z6982 u94 94),Z2325,Z2325⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z670 14),(R Z5374 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u65 Z1689 65),Z6394,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,(R Z7132 u94 94),Z2467,Z2467⟩,Z3729⟩,⟨⟨(R u4 Z973 4),(R Z5550 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1948,Z6692,Z1948,Z1948⟩,⟨(R u53 Z2724 53),Z7295,(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4216 u87 87) u106 106)⟩⟩,⟨⟨⟨Z228,(R Z4684 u124 124),Z228,Z228⟩,⟨(R u121 Z1277 121),Z5846,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6884,Z2216,Z2216⟩,⟨(R u57 Z3000 57),Z7508,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,(R Z5194 u87 87),Z546,Z546⟩,⟨(R Z1470 u61 61),(R Z6194 u94 94),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u14 Z2355 14),Z7034,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3538,(R Z7760 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z716 15),Z5424,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1787 u39 39),Z6474,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2493,Z7173,Z2493,Z2493⟩,Z3786⟩,⟨⟨(R u68 Z1013 68),Z5580,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,Z6734,Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z7328,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4304 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4330 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z5666 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1976,Z6744,Z1976,Z1976⟩,⟨(R u53 Z2759 53),Z7339,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R Z4698 u124 124),Z264,Z264⟩,⟨Z1300,(R Z5867 u124 124),Z1300,Z1300⟩,⟨Z2222,Z6892,Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z7518,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5212 u87 87) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z6218,Z1487,Z1487⟩,⟨(R u14 Z2361 14),(R Z7043 u94 94),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3563,Z7772,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z721 15),(R Z5444 u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 Z1802 103),Z6502,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2503 u128 128),Z7179,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4420,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z5699 u124 124),Z1100,Z1100⟩,⟨(R (R Z2055 u39 39) u56 56),Z6775,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2901 120),Z7366,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z347 4),Z5080,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z6018,Z1338,Z1338⟩,⟨Z2242,Z6917,Z2242,Z2242⟩,⟨Z3072,(R Z7591 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5257 u87 87),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1553,Z6278,Z1553,Z1553⟩,⟨(R u15 Z2408 15),Z7070,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3596⟩,⟨⟨(R u65 Z843 65),Z5475,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z6558 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2601,Z7218,Z2601,Z2601⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4570 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,(R Z5773 u106 106),Z1134,Z1134⟩,⟨(R u57 Z2086 57),Z6809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7424 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5135 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z6090,Z1368,Z1368⟩,⟨(R Z2293 u124 124),Z6942,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7692 u94 94),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z5311 u87 87) u124 124),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 Z1637 96),Z6336,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2450 u79 79),Z7109,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3707⟩,⟨⟨Z915,(R Z5507 u124 124),Z915,Z915⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6638,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2662 u119 119),Z7259,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z4167⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4646,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5815 u124 124),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2161,(R Z6846 u94 94),Z2161,Z2161⟩,⟨(R u57 Z2949 57),Z7458,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z490 u106 106),Z5171,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1419 u32 32),Z6154,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2342,(R Z6995 u94 94),Z2342,Z2342⟩,⟨Z3451,(R Z7736 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z678 14),(R Z5387 u124 124),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨Z2472,Z7140,Z2472,Z2472⟩,Z3738⟩,⟨⟨(R u4 Z986 4),Z5559,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1955,Z6716,Z1955,Z1955⟩,⟨(R u53 Z2731 53),Z7300,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4236 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),Z5672,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2010 103),Z6753,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2763 53),Z7348,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4725 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1311,Z5966,Z1311,Z1311⟩,⟨Z2226,Z6898,Z2226,Z2226⟩,⟨(R u57 Z3015 57),(R Z7527 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5219 u87 87) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z6234,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2365 62),Z7050,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z725 15),Z5448,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1815,Z6518,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7185,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4504 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,(R Z5754 u106 106),Z1105,Z1105⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6783 u94 94),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7383,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z5088,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1342,Z6040,Z1342,Z1342⟩,⟨Z2254,(R Z6922 u94 94),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7600,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z644,(R (R (R Z5274 u87 87) u106 106) u124 124),Z644,Z644⟩,⟨(R u15 Z1567 15),Z6288,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2417 15),Z7076,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3637⟩,⟨⟨Z864,Z5482,Z864,Z864⟩,⟨(R u68 Z1857 68),Z6581,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2609,(R Z7228 u94 94),Z2609,Z2609⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4585 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R (R Z5787 u106 106) u124 124),Z1151,Z1151⟩,⟨(R u121 Z2123 121),Z6826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7436,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5150 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z6110,Z1375,Z1375⟩,⟨(R Z2316 u61 61),(R Z6949 u94 94),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3333,Z7699,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z663 14),Z5326,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6358,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u64 Z2460 64),Z7119,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3713⟩,⟨⟨Z941,(R Z5529 u124 124),Z941,Z941⟩,⟨(R u117 Z1917 117),Z6658,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2693 120),Z7263,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4662 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5827,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6859,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7479,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u15 Z512 15),Z5178,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1425 96),Z6170,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2347,Z7004,Z2347,Z2347⟩,⟨Z3463,(R Z7743 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z709 15),(R Z5400 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1736,Z6434,Z1736,Z1736⟩,⟨Z2481,Z7154,Z2481,Z2481⟩,Z3762⟩,⟨⟨(R u68 Z999 68),Z5566,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z6721 u94 94),Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z7304,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4252 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4366,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5679,Z1076,Z1076⟩,⟨(R (R u103 Z2024 103) u119 119),Z6760,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u117 Z2785 117),(R Z7353 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z5058 u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1317,Z5982,Z1317,Z1317⟩,⟨Z2234,(R Z6907 u94 94),Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z7568 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5227 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 Z1507 62),Z6250,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2376,(R Z7058 u94 94),Z2376,Z2376⟩,⟨Z3582,Z7834,Z3582,Z3582⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5464 u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1827 4),(R Z6538 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7197,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4512,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R Z5760 u106 106),Z1118,Z1118⟩,⟨Z2067,Z6789,Z2067,Z2067⟩,⟨(R u57 Z2917 57),Z7389,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),Z5096,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,Z6054,Z1349,Z1349⟩,⟨Z2267,Z6928,Z2267,Z2267⟩,⟨Z3211,(R Z7633 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5285 u87 87),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1571,Z6306,Z1571,Z1571⟩,⟨Z2430,(R Z7085 u94 94),Z2430,Z2430⟩,Z3647⟩,⟨⟨Z899,Z5489,Z899,Z899⟩,⟨(R u68 Z1863 68),Z6602,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,Z7242,Z2623,Z2623⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4596,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1183,Z5796,Z1183,Z1183⟩,⟨(R Z2131 u106 106),Z6834,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),(R Z7445 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,Z5157,Z436,Z436⟩,⟨Z1389,Z6126,Z1389,Z1389⟩,⟨(R Z2321 u61 61),(R Z6972 u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,Z7707,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z667 14),Z5339,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6374,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2464 64),(R Z7128 u94 94),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3721⟩,⟨⟨Z967,(R Z5544 u106 106),Z967,Z967⟩,⟨Z1939,Z6678,Z1939,Z1939⟩,⟨(R u120 Z2705 120),Z7284,(R u120 Z2705 120),(R u120 Z2705 120)⟩,(R Z4196 u87 87)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4674,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5840 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z6875,Z2213,Z2213⟩,⟨(R u121 Z2981 121),Z7486,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z541 u79 79),Z5186,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1444 u124 124),Z6182,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u14 Z2352 14),Z7024,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3530,(R Z7754 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z713 15),(R Z5409 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1763 u106 106),Z6462,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2487,Z7163,Z2487,Z2487⟩,Z3778⟩,⟨⟨(R u68 Z1008 68),(R Z5574 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z6728,Z1968,Z1968⟩,⟨(R u117 Z2747 117),Z7321,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4398,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,(R Z5690 u124 124),Z1090,Z1090⟩,⟨(R (R u103 Z2029 103) u119 119),Z6768,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u53 Z2819 53),(R Z7359 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5070 u87 87) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,Z6002,Z1330,Z1330⟩,⟨Z2238,Z6912,Z2238,Z2238⟩,⟨(R u64 Z3057 64),Z7582,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5234 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1517 14),Z6260,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7064,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3591⟩,⟨⟨(R u96 Z804 96),(R Z5468 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),(R Z6550 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2581,(R Z7205 u94 94),Z2581,Z2581⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4562 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R Z5767 u106 106),Z1125,Z1125⟩,⟨(R u120 Z2072 120),Z6797,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7401 u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z378 68),Z5109,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,Z6074,Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6936 u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7648 u94 94),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z655 14),(R Z5297 u87 87),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1583 96),Z6322,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2438 103),(R Z7097 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3675⟩,⟨⟨Z908,(R Z5496 u124 124),Z908,Z908⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6618,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2647,(R Z7250 u94 94),Z2647,Z2647⟩,Z4132⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4612 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),Z5802,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2151,(R Z6842 u94 94),Z2151,Z2151⟩,⟨(R u121 Z2945 121),(R Z7450 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,Z5164,Z464,Z464⟩,⟨Z1393,Z6142,Z1393,Z1393⟩,⟨Z2328,Z6983,Z2328,Z2328⟩,⟨Z3373,Z7727,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z671 14),(R Z5375 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u65 Z1692 65),Z6402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),(R Z7133 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3730⟩,⟨⟨(R u4 Z976 4),Z5552,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1949,Z6694,Z1949,Z1949⟩,⟨(R u53 Z2725 53),Z7296,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u14 Z243 14),Z4689,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u121 Z1279 121),(R Z5851 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6885,Z2217,Z2217⟩,⟨(R u57 Z3001 57),Z7509,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5201 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),Z6202,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2356 62),Z7037,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3539,(R Z7761 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z717 15),Z5425,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1788 u39 39),Z6478,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2495,Z7174,Z2495,Z2495⟩,Z3787⟩,⟨⟨(R u68 Z1015 68),(R Z5585 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,Z6737,Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z7329,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4334,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R Z5667 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2005 103),Z6745,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2760 53),Z7340,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R Z4700 u124 124),Z270,Z270⟩,⟨Z1302,Z5954,Z1302,Z1302⟩,⟨Z2223,Z6895,Z2223,Z2223⟩,⟨(R u57 Z3012 57),(R Z7522 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5213 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),Z6222,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2362 62),Z7044,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3566,Z7773,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z722 15),Z5445,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1803 103),Z6510,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2504 u128 128),Z7182,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4476 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,Z5701,Z1101,Z1101⟩,⟨(R u103 Z2058 103),Z6776,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2904 120),Z7367,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z351 4),Z5081,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1339 u94 94),Z6022,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2243,Z6919,Z2243,Z2243⟩,⟨Z3076,(R Z7593 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z5268 u87 87) u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1564,Z6280,Z1564,Z1564⟩,⟨(R u15 Z2411 15),Z7071,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R Z5478 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z6562 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2602,Z7221,Z2602,Z2602⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4572 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5776 u106 106) u124 124),Z1135,Z1135⟩,⟨(R u57 Z2089 57),(R Z6819 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z7425,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5137,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z6094,Z1370,Z1370⟩,⟨(R (R Z2294 u106 106) u124 124),Z6943,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7693 u94 94),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u14 Z660 14),(R Z5317 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1638 96),Z6338,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,Z7113,Z2454,Z2454⟩,Z3708⟩,⟨⟨Z916,(R Z5522 u106 106),Z916,Z916⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6642,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2665 u119 119),Z7260,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4650,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5820 u124 124),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2189,Z6851,Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z7474,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5172,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),Z6156,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2344,(R Z6997 u94 94),Z2344,Z2344⟩,⟨Z3456,(R Z7737 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z706 15),Z5390,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1726,Z6422,Z1726,Z1726⟩,⟨(R u64 Z2473 64),Z7141,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3739⟩,⟨⟨(R u4 Z987 4),Z5561,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z6717,Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z7301,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4242 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z5673,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2012 103),(R Z6754 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7349,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4726 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1313,Z5970,Z1313,Z1313⟩,⟨Z2228,Z6901,Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R Z7528 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5221 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z6236,Z1499,Z1499⟩,⟨(R u14 Z2366 14),Z7053,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3575,Z7791,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z728 15),Z5449,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,Z6526,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7191,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4509,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z5755 u106 106),Z1108,Z1108⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6784,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R (R u120 (R Z2909 u119 119) 120) u128 128),Z7384,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z5090,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1343,Z6042,Z1343,Z1343⟩,⟨Z2263,Z6923,Z2263,Z2263⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7601,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z645,(R (R Z5276 u87 87) u106 106),Z645,Z645⟩,⟨Z1568,Z6294,Z1568,Z1568⟩,⟨(R u15 Z2420 15),Z7077,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3642⟩,⟨⟨Z882,(R Z5485 u124 124),Z882,Z882⟩,⟨(R u68 Z1859 68),Z6582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2610,Z7235,Z2610,Z2610⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4586 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1154,Z5789,Z1154,Z1154⟩,⟨(R u121 Z2125 121),(R Z6829 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7439,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5151 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z6114,Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z6960,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3337,Z7701,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z664 14),Z5332,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6362 u94 94),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2461,Z7120,Z2461,Z2461⟩,Z3716⟩,⟨⟨Z958,Z5531,Z958,Z958⟩,⟨Z1924,Z6662,Z1924,Z1924⟩,⟨(R u120 Z2698 120),Z7269,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4664 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R Z5829 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6865,Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7480,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z517,(R Z5180 u124 124),Z517,Z517⟩,⟨(R u96 Z1426 96),Z6172,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2348,Z7005,Z2348,Z2348⟩,⟨Z3489,(R Z7744 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z710 15),Z5402,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1760 u106 106),Z6442,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2482,Z7158,Z2482,Z2482⟩,Z3763⟩,⟨⟨(R u68 Z1002 68),Z5567,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z6722,Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R Z7310 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4368,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5680,Z1082,Z1082⟩,⟨(R (R u103 Z2026 103) u119 119),Z6761,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u117 Z2786 117),(R Z7356 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,(R Z5059 u87 87),Z334,Z334⟩,⟨Z1322,Z5986,Z1322,Z1322⟩,⟨Z2235,Z6908,Z2235,Z2235⟩,⟨(R u121 Z3040 121),Z7574,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5228 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1508 14),Z6252,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7059,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3585,Z7837,Z3585,Z3585⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5465 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1828 4),(R Z6542 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7198,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4554 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R Z5761 u106 106),Z1121,Z1121⟩,⟨(R u120 Z2068 120),Z6790,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2921 57),Z7390,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z5099 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1352,Z6058,Z1352,Z1352⟩,⟨Z2268,Z6929,Z2268,Z2268⟩,⟨(R u64 Z3221 64),Z7639,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5289 u87 87) u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u15 Z1572 15),(R Z6310 u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2432 103),Z7086,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3649⟩,⟨⟨Z901,(R Z5491 u124 124),Z901,Z901⟩,⟨(R u68 Z1864 68),Z6606,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,Z7244,Z2634,Z2634⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4600,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1185,Z5797,Z1185,Z1185⟩,⟨Z2145,Z6835,Z2145,Z2145⟩,⟨(R u121 Z2942 121),(R Z7447 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z5158,Z440,Z440⟩,⟨Z1390,(R Z6130 u94 94),Z1390,Z1390⟩,⟨Z2322,Z6978,Z2322,Z2322⟩,⟨Z3353,Z7708,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z668 14),(R Z5360 u124 124),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6382,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2465,(R Z7129 u94 94),Z2465,Z2465⟩,Z3722⟩,⟨⟨(R Z968 u87 87),(R Z5546 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1942,Z6682,Z1942,Z1942⟩,⟨(R Z2716 u124 124),Z7287,(R Z2716 u124 124),(R Z2716 u124 124)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4676,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5842,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,Z6878,Z2214,Z2214⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7491 u94 94),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5191 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨Z2353,Z7028,Z2353,Z2353⟩,⟨Z3531,(R Z7756 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z714 15),Z5411,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1764 u106 106),Z6466,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2489,Z7164,Z2489,Z2489⟩,Z3780⟩,⟨⟨(R u68 Z1010 68),Z5576,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,Z6732,Z1969,Z1969⟩,⟨(R u117 Z2748 117),(R Z7322 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4410 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z5692,Z1093,Z1093⟩,⟨Z2030,(R Z6769 u94 94),Z2030,Z2030⟩,⟨(R u53 Z2821 53),(R Z7360 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z5072 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1335 u94 94),Z6006,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2239,Z6913,Z2239,Z2239⟩,⟨(R u64 Z3069 64),Z7584,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5248 u87 87) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u62 Z1518 62),Z6262,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7065,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3593⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5470 u106 106) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),(R Z6553 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2582,Z7212,Z2582,Z2582⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4563 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1126 u94 94),(R Z5768 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2073 120),Z6800,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2930 121),Z7402,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),Z5110,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,Z6078,Z1363,Z1363⟩,⟨(R Z2290 u106 106),Z6937,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7649 u94 94),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z5300 u87 87) u124 124),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1586 96),Z6326,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2439,Z7098,Z2439,Z2439⟩,Z3677⟩,⟨⟨Z911,Z5498,Z911,Z911⟩,⟨(R u117 Z1903 117),Z6622,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,(R Z7252 u94 94),Z2649,Z2649⟩,Z4143⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),(R Z5804 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2154,(R Z6843 u94 94),Z2154,Z2154⟩,⟨Z2946,(R Z7451 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z469,Z5165,Z469,Z469⟩,⟨Z1394,Z6146,Z1394,Z1394⟩,⟨Z2330,Z6988,Z2330,Z2330⟩,⟨Z3413,(R Z7733 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z672 14),(R Z5376 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1694 65),Z6406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,(R Z7134 u94 94),Z2469,Z2469⟩,Z3733⟩,⟨⟨(R u4 Z978 4),Z5554,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1950,Z6702,Z1950,Z1950⟩,⟨(R u53 Z2726 53),(R Z7297 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4224 u87 87)⟩⟩,⟨⟨⟨(R u14 Z248 14),Z4690,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1280 121),(R Z5854 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6886,Z2219,Z2219⟩,⟨(R u57 Z3002 57),(R Z7512 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5205 u87 87) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),Z6206,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u14 Z2357 14),Z7038,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3540,(R Z7763 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z718 15),Z5426,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1789,Z6482,Z1789,Z1789⟩,⟨Z2498,Z7176,Z2498,Z2498⟩,Z3789⟩,⟨⟨(R u68 Z1016 68),(R Z5663 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z6738 u94 94),Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u119 119),Z7332,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z4311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27495 ok27495)
