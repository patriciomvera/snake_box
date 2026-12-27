import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s41293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 7305577264003856629774) (lf 90117)) (node (lf 99517413499043) (lf 139646432886789) (lf 7969840217733447778360) (lf 99517413499043)) (node (lf 4765294659) (lf 927837188803641390) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 1022435872064864268) (lf 15101321377) (lf 15101321377))) (node (node (lf 1812062219) (lf 3506491) (lf 7674584206371291693076) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 1144052852877934716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 9371954894725486215220) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1022431474957811738) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 3285391) (lf 7969714100451206758426) (lf 12013707411)) (node (lf 11879702697) (lf 1026933971449659420) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353737) (lf 1080966172667232314) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 1022439173015715888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102264984453258) (lf 131950321729564) (lf 1044943975939096608) (lf 102264984453258)) (node (lf 11511025036863824265240) (lf 1135001672419295276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882121) (lf 9372081014206750490710) (lf 66526426882121) (lf 66526426882121)) (node (lf 139654554501334) (lf 5534689831825006821388) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1335435) (lf 3195163) (lf 7969714093854136991758) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1144016568994218042) (lf 1044949475376365628) (lf 88858040197222780681601030)) (node (lf 15369543875) (lf 8486511175887282241582) (lf 15369543875) (lf 15369543875)) (node (lf 59930162274341) (lf 1130517865209397262) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 7674692292762348781588) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 95661135872028) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784587) (lf 963883575726948406) (lf 52232238784587) (lf 52232238784587)) (node (lf 9224444023323630321834) (lf 1022420480244023328) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268876947) (lf 3424633) (lf 7969840201240773361690) (lf 10268876947)) (node (lf 12550840499) (lf 126450683035676) (lf 12550840499) (lf 12550840499)) (node (lf 14564352149) (lf 1135009369001230394) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 124807186726972) (lf 974899) (lf 974899))) (node (node (lf 4093911069) (lf 94566925910060) (lf 7674674287159932289060) (lf 4093911069)) (node (lf 94905178124557991190806554) (lf 9298122878036193493036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 1135039055815114842) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020088513050675347516) (lf 6789095450437302304780) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3211559) (lf 7674692289463813898254) (lf 319495)) (node (lf 3825541159) (lf 123154228576346) (lf 1044957173300052048) (lf 3825541159)) (node (lf 118211393151171) (lf 927840484519755828) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400238163494748198) (lf 1022439171136667668) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13892706443) (lf 3227993) (lf 6789122477532624715798) (lf 13892706443)) (node (lf 26941189316623) (lf 98962086723612) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 8053801014) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484269) (lf 1022420480512458788) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797335) (lf 3473791) (lf 747685503234785312) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 126451891093532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1135020364117262414) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 124808529051710) (lf 2056371) (lf 2056371))) (node (node (lf 999887088542466190) (lf 927837189676056622) (lf 7674674288259443916838) (lf 999887088542466190)) (node (lf 68723570810925) (lf 9298194935630231552044) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 9371981942711529554020) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114833121) (lf 7231862344203410636812) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1384583) (lf 3260721) (lf 6789095454835348815892) (lf 1384583)) (node (lf 3154485291) (lf 1144037459110920199) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 8265105214304626065460) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 1130517865746268182) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456911) (lf 3375457) (lf 7674674279463350894614) (lf 11879456911)) (node (lf 1071953480082866318) (lf 8053506076) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12396644407632502259728) (lf 138546787582006) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718439) (lf 1130517866820010022) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 102263507337244) (lf 1044936279357587488) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 9371729710346070769708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1035945568885227606) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 1022439175163199568) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 1008905281503756340) (lf 846773491130138672) (lf 2617548835)) (node (lf 69823216705583) (lf 1026916379263418414) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338137) (lf 1022398488668962828) (lf 6510338137) (lf 6510338137)) (node (lf 3547567) (lf 7674692288364302270476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 7305586271203111387150) (lf 286731)) (node (lf 125905692598437) (lf 927843786880041018) (lf 972878680487870520) (lf 125905692598437)) (node (lf 13356277955) (lf 8265105211006091182126) (lf 13356277955) (lf 13356277955)) (node (lf 15101206689) (lf 1022398488803180558) (lf 15101206689) (lf 15101206689))) (node (node (lf 10403029131) (lf 3244351) (lf 1044926382947483668) (lf 10403029131)) (node (lf 26941055082509) (lf 837764092583575580) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624713357) (lf 9371981916323250487348) (lf 13624713357) (lf 13624713357)) (node (lf 2056429) (lf 1130525562596212762) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 3457393) (lf 1044925283838492698) (lf 14161207443)) (node (lf 132503030833321) (lf 1135020364117164060) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 8412724206189379584058) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 1022420481854636088) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214830107) (lf 138546786828293) (lf 8191327234213792120864) (lf 2214830107)) (node (lf 101716906541208) (lf 8264979109117012951084) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272279) (lf 123153356161114) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466033208) (lf 6493920523659648335884) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597603) (lf 3244321) (lf 1044925283033186318) (lf 1597603)) (node (lf 96218610196643) (lf 1008919575154917454) (lf 999913472794427454) (lf 96218610196643)) (node (lf 1876165) (lf 1026916380605972526) (lf 1876165) (lf 1876165)) (node (lf 107598678076771388835266596) (lf 1022401787740766228) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11610988683) (lf 3457359) (lf 891794094777942036) (lf 11610988683)) (node (lf 130304812884133) (lf 95663551791132) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 1135020364117164086) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194605) (lf 1022425977802244128) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 3187075) (lf 127553684095002) (lf 1237015)) (node (lf 12550824083) (lf 139646433181724) (lf 12550824083) (lf 12550824083)) (node (lf 16443449493) (lf 8265105228598277226574) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 1022425979681292348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878285) (lf 1008900883457245228) (lf 7969840206738331500580) (lf 4093878285)) (node (lf 1126003273486450842) (lf 1080958476085837868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510305309) (lf 1144052852273938522) (lf 6510305309) (lf 6510305309)) (node (lf 2089087) (lf 1044919785340747788) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3375405) (lf 972855590743687182) (lf 1368199)) (node (lf 11342766245) (lf 9060679770) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1144013269854765108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 1130488178931875862) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140973581) (lf 3359067) (lf 6789140491931134230550) (lf 1140973581)) (node (lf 34637770711055) (lf 1080962874132037660) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1035951066443415606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 1022435873675477028) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410069) (lf 94560953008135) (lf 1044926383752790048) (lf 3825410069)) (node (lf 103915996995733) (lf 1135039055815114780) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641470535) (lf 9298167932724164952142) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 122052435230782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122056126677134) (lf 1026916381478387758) (lf 936839987327385638) (lf 122056126677134)) (node (lf 12685107381) (lf 1135001672419835948) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393756520526) (lf 9372081021903331885156) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2072817) (lf 747674508118507532) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1384581) (lf 3473717) (lf 6051252713483388846100) (lf 1384581)) (node (lf 3154468875) (lf 1135032459349426276) (lf 3154468875) (lf 3154468875)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 127558583762966) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940557) (lf 3391845) (lf 7674692293861860409366) (lf 14026940557)) (node (lf 62125695688749) (lf 963872580610506780) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448521) (lf 8265069188806141919290) (lf 14027448521) (lf 14027448521)) (node (lf 17114718383) (lf 127558583894054) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 113258757996572) (lf 8191201133424225517600) (lf 1269787)) (node (lf 34638441930775) (lf 810742496966901804) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 1144031961552732246) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 1130525566756962392) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 1035926879402246196) (lf 7969840213335401267248) (lf 12013838499)) (node (lf 1432213954964668462) (lf 7600896323561772761134) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 53332690018337) (lf 720652912837263372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 972854491232059404) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3326229) (lf 693632412101591054) (lf 548899)) (node (lf 8412490009117514285188) (lf 1008908580038639674) (lf 1044957171689439288) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1008901980485795886) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 1022408384407977998) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 3178821) (lf 7305703368091958116372) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1008900880973791260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906414733) (lf 1144013269855305780) (lf 15906414733) (lf 15906414733)) (node (lf 2056431) (lf 1022407286104293408) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 3391859) (lf 6936768489915630878746) (lf 1220629)) (node (lf 16174686377) (lf 1026938369496236060) (lf 16174686377) (lf 16174686377)) (node (lf 6107586579) (lf 9298167921729048674362) (lf 6107586579) (lf 6107586579)) (node (lf 16174948529) (lf 1022431476971077688) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537051025421) (lf 139646432673797) (lf 6789194542823244169252) (lf 33537051025421)) (node (lf 33539064487963) (lf 9371783753541599313964) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272265) (lf 125352379449434) (lf 15101272265) (lf 15101272265)) (node (lf 1040507) (lf 8191020978444014092300) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3359011) (lf 6936768483318561112078) (lf 303109)) (node (lf 783718705347707014) (lf 1135020364855738446) (lf 7674737355146901635140) (lf 783718705347707014)) (node (lf 56630687899719) (lf 9298194936729743179822) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1022408384810631188) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961448974183116652550) (lf 3293521) (lf 1044942875622146068) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 1080959575597105180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 1035945568885194806) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177957) (lf 999887084851019808) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777044238889312262) (lf 3416479) (lf 6493992592248802672672) (lf 10256777044238889312262)) (node (lf 31339638579237) (lf 123153356161052) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154915823764) (lf 963883578008715342) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007251) (lf 972880880249536572) (lf 2007251) (lf 2007251))) (node (node (lf 10805764239) (lf 1135001673023848492) (lf 127554355183652) (lf 10805764239)) (node (lf 1548349) (lf 8412724198492798189612) (lf 1548349) (lf 1548349)) (node (lf 191323345518620) (lf 9298194964217533874272) (lf 191323345518620) (lf 191323345518620)) (node (lf 14093884496544902529086) (lf 720652910354235404) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335889) (lf 3359023) (lf 8191237152325639897102) (lf 335889)) (node (lf 11879653541) (lf 139646433181701) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 9297996781644673400884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1022413882503069718) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3490139) (lf 7305658333195195957270) (lf 2214731789)) (node (lf 97318524510351) (lf 102258474139676) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 1144037459110920246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 1022413883576811558) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 98959536390149) (lf 7305703374689027883040) (lf 5973155865)) (node (lf 134702591025317) (lf 1144052852273938460) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 9298185947122674466894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 127558584139844) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756950164750401552) (lf 1144009971790233646) (lf 7969930279830390702118) (lf 10625756950164750401552)) (node (lf 139100906021037) (lf 6862999539014284247086) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321423) (lf 9372081023002843512934) (lf 15101321423) (lf 15101321423)) (node (lf 3162371) (lf 792710504392294412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646737) (lf 3522871) (lf 720657308400746516) (lf 1646737)) (node (lf 11611234467) (lf 1135033558861054054) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 1080962874132348980) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1022408385213284378) (lf 909421) (lf 909421))) (node (node (lf 7674638256168252850316) (lf 3408231) (lf 936831191234363414) (lf 7674638256168252850316)) (node (lf 11215841098488869093392) (lf 1035930175722176540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573321) (lf 8265105217603160948794) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171728) (lf 1022420481317765168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 50031738707987) (lf 123151744991237) (lf 972865486348337184) (lf 50031738707987)) (node (lf 93696104730989123407855638) (lf 810742498980167724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 8855473100950141190230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 5903597691702104670220) (lf 8523800663) (lf 8523800663))) (node (node (lf 8338730055520019054755) (lf 1135006071204577332) (lf 999895880608235568) (lf 8338730055520019054755)) (node (lf 12685025441) (lf 8412553062806469427246) (lf 12685025441) (lf 12685025441)) (node (lf 6510223393) (lf 1022408384273760268) (lf 6510223393) (lf 6510223393)) (node (lf 3178765) (lf 1044949472155140108) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 720654009865863182) (lf 1138823)) (node (lf 1368103) (lf 102263507845178) (lf 127555965796412) (lf 1368103)) (node (lf 1459221259681832964) (lf 95665565417518) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1892579) (lf 1022420479036063758) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 828743699457835028) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 94566053412892) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376204) (lf 1080966172666970166) (lf 129756332376204) (lf 129756332376204)) (node (lf 1859755) (lf 1130500274231050272) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3539315) (lf 828746997992718362) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 1135024762163740700) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 9371972912422530613306) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 1022439173552586808) (lf 958547) (lf 958547))) (node (node (lf 33537319477269) (lf 783720902088310828) (lf 8191147092427720228900) (lf 33537319477269)) (node (lf 94905178124558541550665770) (lf 963864884297777196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087627) (lf 126451891093594) (lf 6376087627) (lf 6376087627)) (node (lf 2089211) (lf 6789077436038792790028) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3260709) (lf 828740400922951694) (lf 1351813)) (node (lf 1035923583015338118) (lf 1144031961552699397) (lf 1044949475913236548) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1135002771931463726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 1022420479438716948) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961593105863866925062) (lf 3473751) (lf 1044949472692011028) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 98959670804508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945487) (lf 123151745499190) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484325) (lf 138004279853088) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642899) (lf 3359103) (lf 7305649331493499338784) (lf 14429642899)) (node (lf 33538661720085) (lf 125352379449372) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1026933971449757774) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1130525564877914172) (lf 2023635) (lf 2023635))) (node (node (lf 14966546583) (lf 810743599498428462) (lf 8191147093527231856678) (lf 14966546583)) (node (lf 33539064438813) (lf 1026915281094344748) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 1135030259722158176) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783983) (lf 1044923083875680268) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 598057) (lf 3522863) (lf 6789077440436839301140) (lf 598057)) (node (lf 15637815465) (lf 1026943869403299936) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 927840487338524724) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 1130506870629826582) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 3342685) (lf 792716001950433302) (lf 5436088337)) (node (lf 131403384938639) (lf 123151745204252) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 1135033558256894006) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 124805710331942) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877015) (lf 3624108037) (lf 1044931881311010848) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 783720899202629676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1135020364117508174) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549861) (lf 1022439174492110918) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164750401552) (lf 927840488210939956) (lf 828759092620623920) (lf 10625756950164750401552)) (node (lf 139100905971885) (lf 9371756733043346669614) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587351) (lf 1144052852273938552) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 1044931879968833548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379454317793767374980) (lf 3359035) (lf 6493992585651732906004) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 1144046255673950320) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 8412724202890844700724) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 846761398985261082) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 3359083) (lf 1044957169407737878) (lf 1812127763)) (node (lf 97318524526761) (lf 1144016568389681180) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948553) (lf 9371909862027747311674) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792527724592) (lf 1022425978875985968) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10404369013426366930962) (lf 125353251864604) (lf 7674728328156437577760) (lf 10404369013426366930962)) (node (lf 66524279136309) (lf 94564040228908) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 9298239994716249522262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 6936615359831718608908) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274378863047984037892) (lf 125353251864630) (lf 1044949474571059248) (lf 88255274378863047984037892)) (node (lf 1515681) (lf 9371783754641110941742) (lf 1515681) (lf 1515681)) (node (lf 15101321433) (lf 846753702403866636) (lf 15101321433) (lf 15101321433)) (node (lf 3293453) (lf 6124985643284297842702) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 6051207674188580175886) (lf 155653)) (node (lf 125905692565667) (lf 139646903238710) (lf 8191201146618365050936) (lf 125905692565667)) (node (lf 5033730115) (lf 9298086850338686091310) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 1022439170599796748) (lf 15101272273) (lf 15101272273))) (node (node (lf 2885902347) (lf 3522875) (lf 1044925283435839508) (lf 2885902347)) (node (lf 1417261) (lf 783720896249823260) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8855464075059188760628) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 1130517866014703642) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 3375473) (lf 8191075029336124031002) (lf 14161191059)) (node (lf 11879702673) (lf 1035941170838618140) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 102262635184186) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177961) (lf 1130525564072607792) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143888236565) (lf 131950455947292) (lf 7969930276531855818784) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 1144008871808253996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882073) (lf 1026943867054456922) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988264583256) (lf 5682263784414951669772) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597579) (lf 3244315) (lf 8191075022739054264334) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 963883579015348302) (lf 8191327249606954909756) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 8855446057362144362542) (lf 1646789) (lf 1646789)) (node (lf 64328208785445) (lf 1022435872199081998) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887652997285959254020) (lf 3260743) (lf 7969840197942238478356) (lf 9887652997285959254020)) (node (lf 130304007577765) (lf 837765192095219740) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784583) (lf 113255738097718) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 87967574507552) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 3449251) (lf 8191201130125690634266) (lf 12147925139)) (node (lf 12148170915) (lf 131948912263196) (lf 12148170915) (lf 12148170915)) (node (lf 14161584277) (lf 1144016568390189114) (lf 14161584277) (lf 14161584277)) (node (lf 811091) (lf 138001326260284) (lf 811091) (lf 811091))) (node (node (lf 33537050976269) (lf 837764097616855084) (lf 1044936279626022948) (lf 33537050976269)) (node (lf 103916399648923) (lf 9371909854331165917228) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 1144046255204073562) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549821) (lf 6936669403027247153164) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 581639) (lf 3227943) (lf 7969840194643703595022) (lf 581639)) (node (lf 3288670245) (lf 123151745499143) (lf 1044957173836922968) (lf 3288670245)) (node (lf 127007486173379) (lf 98962086740020) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 1130525562193559572) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13892968591) (lf 3277145) (lf 7305631311597431685142) (lf 13892968591)) (node (lf 34637904994319) (lf 1008905279020367900) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439662223) (lf 138546787336246) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941677) (lf 124805576114212) (lf 1941677) (lf 1941677))) (node (node (lf 3825410071) (lf 3506559) (lf 7305658338692754096160) (lf 3825410071)) (node (lf 101716973740197) (lf 1135033558256893980) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317923927) (lf 1144027563506221134) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859795) (lf 138002668585022) (lf 1859795) (lf 1859795))) (node (node (lf 122056529363094) (lf 1008901980485435397) (lf 1044936279760240678) (lf 122056529363094)) (node (lf 68723570810909) (lf 9371981911925203976236) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451415) (lf 9298240002412830916708) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089213) (lf 7969732107153134878732) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1646727) (lf 3309873) (lf 6936669407425293664276) (lf 1646727)) (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 8855401024664405458996) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 1022435872735952918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940559) (lf 3490145) (lf 8191183113528157863958) (lf 14026940559)) (node (lf 1071953480082833550) (lf 138546787041308) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12396716465226540187664) (lf 139646433427510) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911055) (lf 1022435873809694758) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 102258473926663) (lf 846764695037116448) (lf 14563942553)) (node (lf 34638441930803) (lf 6862999537914772619308) (lf 34638441930803) (lf 34638441930803)) (node (lf 122609976631495) (lf 1080981565830021206) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 1130525566220091472) (lf 2007221) (lf 2007221))) (node (node (lf 87650737709102135901454371) (lf 1026919680013271092) (lf 7231970450385677025328) (lf 87650737709102135901454371)) (node (lf 69823216672815) (lf 95665565122606) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338129) (lf 1022399588180606988) (lf 6510338129) (lf 6510338129)) (node (lf 3383707) (lf 7969840193544191967244) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 8191029986742780477454) (lf 548875)) (node (lf 125906229469349) (lf 963872583899070522) (lf 999900278654746680) (lf 125906229469349)) (node (lf 13624729795) (lf 8855401021365870575662) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 1022399588314824718) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476770955) (lf 3309887) (lf 6789194534027151147028) (lf 11476770955)) (node (lf 33538393350157) (lf 927836086473162780) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513093) (lf 9298239976024551850036) (lf 15906513093) (lf 15906513093)) (node (lf 1941707) (lf 127558583795738) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3482023) (lf 6494001596149522546714) (lf 12013756563)) (node (lf 11879686289) (lf 1144027563506122780) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 8486511182484352008250) (lf 5839151171) (lf 5839151171)) (node (lf 16175145169) (lf 1130506872911527992) (lf 16175145169) (lf 16175145169))) (node (node (lf 15944730714125) (lf 138547391594524) (lf 1044953871543894048) (lf 15944730714125)) (node (lf 1531963) (lf 8412553061706957799468) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1135030259721961562) (lf 14564384969) (lf 14564384969)) (node (lf 1693419988264353848) (lf 6789068428839538032652) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 6936723447322287325198) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 1008919575289135182) (lf 127557308121150) (lf 127004935774371)) (node (lf 1630279) (lf 9298185929530488422446) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 720657310883774484) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11611021453) (lf 3178833) (lf 936830091722735636) (lf 11611021453)) (node (lf 130303739076749) (lf 1008901980485435420) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1144027563506122806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 1022431475360464928) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256632912558071889926) (lf 3219847) (lf 1044949473094664218) (lf 10256632912558071889926)) (node (lf 837768498751226002) (lf 1026943867054456860) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443285653) (lf 8412679181188222074958) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 936852083230507068) (lf 2023669) (lf 2023669))) (node (node (lf 10805797015) (lf 1026915281966759980) (lf 8191201135623248773156) (lf 10805797015)) (node (lf 1126003273486385306) (lf 94566053789740) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389353501) (lf 9298185957018279116896) (lf 8389353501) (lf 8389353501)) (node (lf 69826975096895) (lf 6493974566855176880140) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1630343) (lf 3440941) (lf 999877188910563342) (lf 1630343)) (node (lf 11879653543) (lf 138546787336197) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 837768492777685044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 1022405086409916438) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3391835) (lf 6936714444521079078934) (lf 2214731791)) (node (lf 61026049777679) (lf 98964099989532) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 1080987063388209206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 1022439172210409508) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893717) (lf 94567060045852) (lf 6789194540624220913696) (lf 5972893717)) (node (lf 99517816152213) (lf 1144046255204073500) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 9371954909019137376334) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 124809468690494) (lf 2007157) (lf 2007157))) (node (node (lf 1318945) (lf 1080959577006932014) (lf 972868784883220518) (lf 1318945)) (node (lf 12685107373) (lf 1144008871808794668) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932669026382) (lf 9298240003512342544486) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 2072801) (lf 8191102043237306908684) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1646725) (lf 3408183) (lf 6493974571253223391252) (lf 1646725)) (node (lf 3959775267) (lf 1135032459483644004) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 1008905279020679220) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022405086678351898) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879587985) (lf 3424613) (lf 7969840199041750106134) (lf 11879587985)) (node (lf 62125695688721) (lf 102260621656092) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206735) (lf 9298086856935755857978) (lf 15101206735) (lf 15101206735)) (node (lf 16040714415) (lf 828759095103651888) (lf 16040714415) (lf 16040714415))) (node (node (lf 32437539397651) (lf 117656804573212) (lf 1044938478380875808) (lf 32437539397651)) (node (lf 31339772698647) (lf 8264952087519248678956) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 9298167937122211463254) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 127558584303704) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476983971) (lf 1080962875541815348) (lf 8191201142220318539824) (lf 11476983971)) (node (lf 12685090993) (lf 7896044228741662457902) (lf 12685090993) (lf 12685090993)) (node (lf 53332689952801) (lf 1022405085738827788) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260681) (lf 999876089398935564) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 8191048001141289992206) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1008908580172857402) (lf 936852081955291196) (lf 8412526037914533249156)) (node (lf 1459205866317692932) (lf 1026916379263713326) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 811075) (lf 1022413881966198798) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 3195205) (lf 7674638249566820237332) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 1026915279751708700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756332376260) (lf 9372080995515052818484) (lf 129756332376260) (lf 129756332376260)) (node (lf 1958091) (lf 1022408385615937568) (lf 1958091) (lf 1958091))) (node (node (lf 29139004497941) (lf 3424627) (lf 792718200973688858) (lf 29139004497941)) (node (lf 16174686353) (lf 1035945568885194780) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078690807826) (lf 9371954898024021098554) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8892402629997261095088) (lf 1130517868027969592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946378253) (lf 139646903238684) (lf 6936768495413189017636) (lf 1946378253)) (node (lf 33539064422427) (lf 927836087278747692) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272217) (lf 1135032458745249882) (lf 15101272217) (lf 15101272217)) (node (lf 1007707) (lf 1044916486805815308) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3178789) (lf 7674638246268285353998) (lf 565253)) (node (lf 8486285992611741450374) (lf 1144027563506122757) (lf 8191246189211708604484) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 1022413882368851988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9961593089371192508422) (lf 3342673) (lf 7674737328758622568468) (lf 9961593089371192508422)) (node (lf 8707655931444491223180) (lf 95665565057052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 1080981565829988406) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 1022439171941974048) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893331) (lf 3441021) (lf 6789140497428692369440) (lf 10268893331)) (node (lf 33538930286629) (lf 1135030259721961500) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070428668052) (lf 9298122896727891165262) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007219) (lf 1130522266342981692) (lf 2007219) (lf 2007219))) (node (node (lf 14966595735) (lf 1135001673158066220) (lf 1044949473765752868) (lf 14966595735)) (node (lf 33539064504365) (lf 1008900882584829996) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1080987063925211232) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 7674566187574735667212) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598033) (lf 3408175) (lf 7969930266636251168782) (lf 598033)) (node (lf 12416524453) (lf 139646903238746) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 9371783757939645825076) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022418280549646358) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3539291) (lf 7674593214670058078230) (lf 3288473613)) (node (lf 97318524477583) (lf 113254932594716) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 1135032458745249846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1022418281623388198) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 98964972404764) (lf 7674638256163890004000) (lf 10268893333)) (node (lf 103915996881045) (lf 783720896786710572) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 9371981930616901648462) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 1022431477910601798) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297089471455658008) (lf 1144009971924451374) (lf 1044949473899970598) (lf 1297089471455658008)) (node (lf 12685058221) (lf 810743596478529582) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1135039055815180400) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 7674638245168773726220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384601) (lf 3178809) (lf 7305631310497920057364) (lf 1384601)) (node (lf 12550774955) (lf 1144040758115811430) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 98964100300852) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1022413882771505178) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3424615) (lf 999881586957074454) (lf 1204243)) (node (lf 11216124826914795126800) (lf 1080966172666970140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573265) (lf 8855401027962940342330) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792662171696) (lf 846773495223779376) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 50031738707979) (lf 123151744991239) (lf 999887084515213344) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 9297969755648862617644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1035945570093285462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 6051171644292049518604) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 1144013270325116980) (lf 8191237171017337569328) (lf 1351717)) (node (lf 1548465) (lf 8855274920576303972398) (lf 1548465) (lf 1548465)) (node (lf 53332287299617) (lf 1022413881831981068) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 8191327223218675843084) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 7231844330904412749838) (lf 1204359)) (node (lf 30239724216359) (lf 102263642062906) (lf 1044943977818144828) (lf 30239724216359)) (node (lf 13490495683) (lf 1135002771931217966) (lf 13490495683) (lf 13490495683)) (node (lf 1859779) (lf 124804099719182) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3342661) (lf 7674674278363839266836) (lf 1155085)) (node (lf 103915460059301) (lf 1135001672419213340) (lf 103915460059301) (lf 103915460059301)) (node (lf 129755929673868) (lf 102262634922038) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056395) (lf 828750299010629664) (lf 2056395) (lf 2056395))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 8191183115727181119514) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1144031961552699420) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 9298194943326812946490) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 1130525564609478712) (lf 958515) (lf 958515))) (node (node (lf 2214830101) (lf 783720902222528556) (lf 1044931881579446308) (lf 2214830101)) (node (lf 94905178124558541550665754) (lf 8486466138791496826924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 1135033558256894042) (lf 6376087579) (lf 6376087579)) (node (lf 2056379) (lf 8191029985643268849676) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3309861) (lf 8191183109130111352846) (lf 1613957)) (node (lf 1384489) (lf 1144031962022789206) (lf 1044949476047454278) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1144009971320422446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 124804502372372) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3490135) (lf 8191327227616722354196) (lf 11745239183)) (node (lf 1433647) (lf 837768490630152220) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 125351037190198) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941733) (lf 1022408385884373028) (lf 1941733) (lf 1941733))) (node (node (lf 963853893275631750) (lf 3383707) (lf 1044925284241145888) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 1135032458745249820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721043) (lf 1035941170838716494) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023603) (lf 127555966099516) (lf 2023603) (lf 2023603))) (node (node (lf 14966546575) (lf 95666437537838) (lf 1044931881713664038) (lf 14966546575)) (node (lf 68723570860077) (lf 9298185928430976794668) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 1144037459111116896) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783967) (lf 6493992581253686394892) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 6936651393026784149524) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1135030260326170720) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 9298086853637220974644) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659657) (lf 124804636590102) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 3277151) (lf 7231916392896497319958) (lf 5436219409)) (node (lf 792729753094504590) (lf 125351036895260) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434513) (lf 1144040757645852726) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1022424878693253158) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780629) (lf 3624108039) (lf 6936804522011184791584) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1144027563506466894) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072821) (lf 127558584156230) (lf 2072821) (lf 2072821))) (node (node (lf 1319065) (lf 927840488345157684) (lf 7674674293757002055728) (lf 1319065)) (node (lf 1135011022429913260) (lf 963865983540707374) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114587343) (lf 124805710831654) (lf 17114587343) (lf 17114587343)) (node (lf 3326211) (lf 8191183108030599725068) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138699) (lf 3391803) (lf 6789140490831622602772) (lf 1138699)) (node (lf 11745452171) (lf 138547391594616) (lf 11745452171) (lf 11745452171)) (node (lf 1695947) (lf 8486511179185817124916) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 1022420479841370138) (lf 909355) (lf 909355))) (node (node (lf 5570256915) (lf 3391851) (lf 6789122479731647971354) (lf 5570256915)) (node (lf 11879702701) (lf 963883575726948380) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 1008908577555562554) (lf 16175079633) (lf 16175079633)) (node (lf 16175194345) (lf 1022431476434206768) (lf 16175194345) (lf 16175194345))) (node (node (lf 10404369013426366930954) (lf 125351036682247) (lf 1044942876427452448) (lf 10404369013426366930954)) (node (lf 66524279136297) (lf 1008900880973873196) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 9372026971011221946454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 639588117061419020) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274414891845003001860) (lf 131950321729590) (lf 8191327243009885143088) (lf 88255274414891845003001860)) (node (lf 1450145) (lf 927837186790375470) (lf 1450145) (lf 1450145)) (node (lf 123710025179297) (lf 1022420478901846028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 6936642382528994508814) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 6124994650483552600078) (lf 548869)) (node (lf 125906229436579) (lf 139646432886791) (lf 1044938479991488568) (lf 125906229436579)) (node (lf 5570601027) (lf 9371873826633658515502) (lf 5570601027) (lf 5570601027)) (node (lf 123709622460577) (lf 1130525561656688652) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5033385995) (lf 3309885) (lf 6936723450620822208532) (lf 5033385995)) (node (lf 26941055131685) (lf 810742494416699420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027415749) (lf 9298185932829023305780) (lf 14027415749) (lf 14027415749)) (node (lf 1958125) (lf 1022435873004388378) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3408241) (lf 1044923084815204378) (lf 10403111059)) (node (lf 16174686383) (lf 1080977167783411740) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906933904) (lf 1135009369000984634) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177937) (lf 127558583975984) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143888236557) (lf 8926461980) (lf 8191291205416773091360) (lf 18143888236557)) (node (lf 12416622761) (lf 7600896322462261133356) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 1035951066443415642) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1693419988264583224) (lf 5903624713299868942348) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1335443) (lf 3178785) (lf 1044923084009897998) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 113258623877198) (lf 1044953873422942268) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 9298167915131978907694) (lf 15369576645) (lf 15369576645)) (node (lf 13134604257418382426180) (lf 127558583697422) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9887652997286160605188) (lf 3342663) (lf 8191201126827155750932) (lf 9887652997286160605188)) (node (lf 103915728511117) (lf 927837185984806940) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 1008919572671742006) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 124805307678752) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147957909) (lf 3473785) (lf 1044938477978222618) (lf 12147957909)) (node (lf 12148170899) (lf 8053800988) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 9372080998813587701818) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 882808887701962812) (lf 811059) (lf 811059))) (node (node (lf 1946329101) (lf 94566926204972) (lf 846766894060372004) (lf 1946329101)) (node (lf 103916399583387) (lf 1008900880974168108) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 138546787582042) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980484285) (lf 7969687071156861091852) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1171591) (lf 3260711) (lf 8191201123528620867598) (lf 1171591)) (node (lf 3825541157) (lf 123154362794074) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1008905279020384308) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 127558583746580) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600842263877932630150) (lf 3293529) (lf 7969714098252183502870) (lf 7600842263877932630150)) (node (lf 61027123601455) (lf 1026919677798285340) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 139646433181750) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1022425978070679588) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 3539327) (lf 7674593220167616217120) (lf 5972893719)) (node (lf 101716973740181) (lf 1144040757645852700) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 8486511193479468286030) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 124809065988158) (lf 1859763) (lf 1859763))) (node (node (lf 122056529363086) (lf 1008901982968873006) (lf 846767993571999782) (lf 122056529363086)) (node (lf 68723570745373) (lf 9298239971626505338924) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451407) (lf 9372026978707803340900) (lf 69825364451407) (lf 69825364451407)) (node (lf 2089201) (lf 8191093036038052151308) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1187973) (lf 3391797) (lf 8191048004439824875540) (lf 1187973)) (node (lf 3154468899) (lf 1080989263820882020) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 963869284357554228) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1022439171270885398) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715085) (lf 3514795) (lf 1044936278686498838) (lf 10805715085)) (node (lf 1071952929991475342) (lf 139646432886812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078771728) (lf 1144052852273938486) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911023) (lf 1022439172344627238) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 102263641554972) (lf 7674692299359418548256) (lf 14564139161)) (node (lf 31339772796967) (lf 7600869300864496861228) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631447) (lf 117655797973078) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 127558584238160) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 1026919680147488820) (lf 7305757426680649449520) (lf 11208532131)) (node (lf 1432179320012849198) (lf 1135002771930923054) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6510338081) (lf 1022401787203895308) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 8191201122429109239820) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 6125012664882062114830) (lf 286739)) (node (lf 125906229502117) (lf 102263507599418) (lf 127555697360952) (lf 125906229502117)) (node (lf 14161600707) (lf 963865985822670894) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 1022405085873045518) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 3350935) (lf 6936768486617095995412) (lf 13624254603)) (node (lf 33538124849165) (lf 963864884028997660) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027366541) (lf 9372026952319524274228) (lf 14027366541) (lf 14027366541)) (node (lf 1941675) (lf 138004279803930) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 3539313) (lf 747682204699901978) (lf 14161240211)) (node (lf 16174686381) (lf 117653784674332) (lf 16174686381) (lf 16174686381)) (node (lf 5839151123) (lf 8855446063959214129210) (lf 5839151123) (lf 5839151123)) (node (lf 16175145137) (lf 124806918291512) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537051025429) (lf 138546786828295) (lf 1044957170078826528) (lf 33537051025429)) (node (lf 34638710399019) (lf 8855274919476792344620) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564384921) (lf 1144037459110920282) (lf 14564384921) (lf 14564384921)) (node (lf 1693419988130136120) (lf 6936642381429482881036) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 106501) (lf 3293473) (lf 7305658328797149446158) (lf 106501)) (node (lf 127005338443943) (lf 1026933973664432206) (lf 999917870841004094) (lf 127005338443943)) (node (lf 47834058006599) (lf 9371972905825460846638) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 1022405086275698708) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 774698310208405636) (lf 3244369) (lf 999880487445446676) (lf 774698310208405636)) (node (lf 130304812884109) (lf 1026916379263352860) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 117653784674358) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 1130517866417356832) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 3375485) (lf 8191327230915257237530) (lf 10256777027746147745798)) (node (lf 1482805) (lf 1035951066443415580) (lf 1482805) (lf 1482805)) (node (lf 134154915823812) (lf 8486466157483194499150) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056437) (lf 1022431477239513148) (lf 2056437) (lf 2056437))) (node (node (lf 10805797007) (lf 1080958477495304236) (lf 1044938478649311268) (lf 10805797007)) (node (lf 9224218816401005428890) (lf 1135001672419590188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402653) (lf 9371972933313251541088) (lf 8389402653) (lf 8389402653)) (node (lf 69826438225983) (lf 6789122472035066576908) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 139271) (lf 3457325) (lf 7305793436785970806798) (lf 139271)) (node (lf 12416524455) (lf 138546787336199) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 8264979113515059462196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1022407285433204758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3440987) (lf 1044925283570057238) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 1135006070465789980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 123153356161078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 1130525563267301412) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825475609) (lf 95666437472284) (lf 6936768493214165762080) (lf 3825475609)) (node (lf 103916265447573) (lf 138546787581980) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 8486529207877977800782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 138003608223806) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528777241) (lf 95666438078510) (lf 999890383050096678) (lf 53328528777241)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 123710025162959) (lf 9372026979807314968678) (lf 123710025162959) (lf 123710025162959)) (node (lf 1974497) (lf 6789194529629104635916) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1253521) (lf 3424567) (lf 6789122476433113088020) (lf 1253521)) (node (lf 3959775243) (lf 1144039658604183652) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 1026919677798596660) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 1130491477735243802) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14027071633) (lf 3457381) (lf 8191201127926667378710) (lf 14027071633)) (node (lf 62125695672361) (lf 1008908577555300380) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948559) (lf 9371873833230728282170) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762097385646) (lf 1022418282294476848) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437539397643) (lf 8926216220) (lf 891800691847708704) (lf 32437539397643)) (node (lf 34638307581975) (lf 8486313016404165951532) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 9371954913417183887446) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 127558584352862) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 98964972961844) (lf 1044938479454617648) (lf 12013854883)) (node (lf 12685090977) (lf 837765194242801710) (lf 12685090977) (lf 12685090977)) (node (lf 6510288977) (lf 1130491476795719692) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 127552744570892) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 6125039686479826386958) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1026922978548154426) (lf 972880879511126076) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1035923578652672046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811043) (lf 1022418280012775438) (lf 811043) (lf 811043))) (node (node (lf 11476885643) (lf 3227973) (lf 1044931880505704468) (lf 11476885643)) (node (lf 97318390292645) (lf 1035922479140667420) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766885004) (lf 102260621656118) (lf 114362766885004) (lf 114362766885004)) (node (lf 1958059) (lf 792721501991600160) (lf 1958059) (lf 1958059))) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 8191147086930162090010) (lf 83417800140907063963435012)) (node (lf 8855234388183685070992) (lf 1080981565829988380) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761491) (lf 8855464078357723643962) (lf 1761491) (lf 1761491)) (node (lf 974965) (lf 1022435875017654328) (lf 974965) (lf 974965))) (node (node (lf 4093878299) (lf 139646432673799) (lf 7674638258362913259556) (lf 4093878299)) (node (lf 34638576115739) (lf 927836089292013612) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008925627905540248) (lf 1144039658134208602) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 5903633720499123699724) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3195173) (lf 7969786151448175050766) (lf 1155205)) (node (lf 1035920284480454790) (lf 1144027563506122759) (lf 1044943978355015748) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 9298239972726016966702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1022418280415428628) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723237347941498886) (lf 3227987) (lf 8191246162823429537812) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 1135002771930857500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 117655797940278) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974509) (lf 1130525562998865952) (lf 1974509) (lf 1974509))) (node (node (lf 118207768879251) (lf 3473789) (lf 6936714450018637217824) (lf 118207768879251)) (node (lf 33538930286613) (lf 1144037459110920220) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154513055892) (lf 9371909873022863589454) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056439) (lf 999902478013808700) (lf 2056439) (lf 2056439))) (node (node (lf 14966595727) (lf 1144008872278605868) (lf 1044957170347261988) (lf 14966595727)) (node (lf 33539064504349) (lf 9298167914032467279916) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 9298240000213807661152) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544365527102) (lf 7969714092754625363980) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335897) (lf 3440943) (lf 8191327224318187470862) (lf 335897)) (node (lf 15637749925) (lf 139646433181703) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 927840485325258804) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 846759199962005526) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 3244381) (lf 1044926383081701398) (lf 5435957261)) (node (lf 131403519221927) (lf 117653515976732) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1144039658134208566) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 846767996055027750) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780631) (lf 98959536390151) (lf 7969786161343779700768) (lf 10805780631)) (node (lf 134702322458773) (lf 6862972516317008347180) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 9298239990318203011150) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 1130517868967493702) (lf 8389566517) (lf 8389566517))) (node (node (lf 1297089471455658000) (lf 98964972421172) (lf 8191327237512327004198) (lf 1297089471455658000)) (node (lf 16980091061) (lf 8855247898978539700270) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579599) (lf 1144046255204139120) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227907) (lf 7969786150348663422988) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646745) (lf 3227961) (lf 8191075026037589147668) (lf 1646745)) (node (lf 11611234443) (lf 1144040758250029158) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1135006070466101300) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022418280818081818) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3457383) (lf 127553415659542) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 102262634922012) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595473) (lf 963872582892437562) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 1130506872374657072) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10404224881745549475850) (lf 123154362794012) (lf 127554086748192) (lf 10404224881745549475850)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9298194958719975735382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 6124958620587021942796) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 102263507337270) (lf 7969930285327948841008) (lf 55528894341157)) (node (lf 1548449) (lf 837765196256067630) (lf 1548449) (lf 1548449)) (node (lf 12986944728738332016672) (lf 1130500272888872972) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244301) (lf 1044953870201716748) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 7305631307199385174030) (lf 1597575)) (node (lf 56628003282983) (lf 1135009369605242938) (lf 7969930291925018607676) (lf 56628003282983)) (node (lf 1614019) (lf 1144009971320176686) (lf 1614019) (lf 1614019)) (node (lf 1859747) (lf 1022425976594284558) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 1044936278552281108) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1144008871808172060) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332327052) (lf 1135009369000722486) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056363) (lf 1022418281220735008) (lf 2056363) (lf 2056363))) (node (node (lf 10182836931263069331460) (lf 3375481) (lf 846761396502233114) (lf 10182836931263069331460)) (node (lf 3959873587) (lf 123151745499164) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 9298239979323086733370) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 127558584041528) (lf 974947) (lf 974947))) (node (node (lf 33537319477261) (lf 810742499852582956) (lf 6936804524210208047140) (lf 33537319477261)) (node (lf 94905178124558541550600218) (lf 8855401020266358947884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107586587) (lf 1144040757645852762) (lf 6107586587) (lf 6107586587)) (node (lf 2072701) (lf 1044917586317459468) (lf 2072701) (lf 2072701)))) (node (node (node (lf 122887) (lf 3326245) (lf 1044936278149627918) (lf 122887)) (node (lf 2751782949) (lf 1144031961552699399) (lf 8191327260602071187536) (lf 2751782949)) (node (lf 118211393167559) (lf 9372080992216517935150) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219142) (lf 1022425976996937748) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 13892722831) (lf 3178841) (lf 1044957169273520148) (lf 13892722831)) (node (lf 34637904994347) (lf 927840484519739420) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439695047) (lf 126450683035702) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 1022418281489170468) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 3408255) (lf 6494001599448057430048) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 1144039658134208540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1080977167783510094) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056419) (lf 127558584074300) (lf 2056419) (lf 2056419))) (node (node (lf 14966513807) (lf 95666571755566) (lf 6936804525309719674918) (lf 14966513807)) (node (lf 68723570860061) (lf 9371972904725949218860) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 9372081019704308629600) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114718431) (lf 6789140486433576091660) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1187975) (lf 3211569) (lf 1044917586854330388) (lf 1187975)) (node (lf 8560118009301034123428) (lf 1135030260460388448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 9371873829932193398836) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 1022425977131155478) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3318163) (lf 7305703369191469744150) (lf 9731956877)) (node (lf 1071953480082866342) (lf 126450682740764) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192777) (lf 1135039055815114806) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 1022425978204897318) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393365) (lf 9060139036) (lf 7305739403486046912544) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 8855220876281263800364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 9372081009808703979598) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 1022435876628267088) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319057) (lf 963869285229969460) (lf 8191183127821809025072) (lf 1319057)) (node (lf 34638576148527) (lf 95663551856686) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621446862) (lf 138001326563388) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3416479) (lf 1044936278015410188) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006739467) (lf 3440955) (lf 738671706910261268) (lf 1006739467)) (node (lf 12550758563) (lf 139646903238776) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 8855446060660679245876) (lf 1663171) (lf 1663171)) (node (lf 811083) (lf 1130506870898262042) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3441003) (lf 6936696432321592819738) (lf 10134659219)) (node (lf 97318524526737) (lf 113255738097692) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 1026922976333479994) (lf 15101206673) (lf 15101206673)) (node (lf 16175194321) (lf 1130517867491098672) (lf 16175194321) (lf 16175194321))) (node (node (lf 12550627475) (lf 125353386082332) (lf 7674737335355692335136) (lf 12550627475)) (node (lf 66524279136281) (lf 1026915279751790636) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 1135024762164019286) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 8190993956846249820172) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274414894044026257412) (lf 8926462006) (lf 846777889176649784) (lf 88255274414894044026257412)) (node (lf 103366442483872) (lf 8265069182209072152622) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321425) (lf 1022425976460066828) (lf 15101321425) (lf 15101321425)) (node (lf 3211535) (lf 666610814337318926) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155659) (lf 3178773) (lf 6789077437138304417806) (lf 155659)) (node (lf 99517413531813) (lf 139647037456438) (lf 936849882932035640) (lf 99517413531813)) (node (lf 5570650179) (lf 963865983809404974) (lf 5570650179) (lf 5570650179)) (node (lf 15101272225) (lf 127558583681036) (lf 15101272225) (lf 15101272225))) (node (node (lf 9597722763) (lf 3162431) (lf 747678906165018644) (lf 9597722763)) (node (lf 33538393350181) (lf 94561624227868) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415693) (lf 9298194940028278063156) (lf 14027415693) (lf 14027415693)) (node (lf 1941731) (lf 1022439171539320858) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3441009) (lf 8191093043734633545754) (lf 12013723795)) (node (lf 11879686313) (lf 113257751363612) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1144016568389943354) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 846777891659677752) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537319477275) (lf 9060679708) (lf 1044949473497317408) (lf 33537319477275)) (node (lf 12416622745) (lf 837764094731173932) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601495359512) (lf 1080987063388209242) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466033208) (lf 6051198665889813790732) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3211553) (lf 6936714440123032567822) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 113258758094926) (lf 972891874627551294) (lf 88859811120685952419553286)) (node (lf 15369576645) (lf 9371954891426951331886) (lf 15369576645) (lf 15369576645)) (node (lf 13134604257418382426148) (lf 1022399588717477908) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 9731940491) (lf 3440975) (lf 1044938477575569428) (lf 9731940491)) (node (lf 103915460010125) (lf 963865983540641820) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1035941170838618166) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 882793494539173920) (lf 8389533805) (lf 8389533805))) (node (node (lf 810731505810817156) (lf 3506553) (lf 999883785980330010) (lf 810731505810817156)) (node (lf 12550824099) (lf 138546787336220) (lf 12550824099) (lf 12550824099)) (node (lf 14564237461) (lf 963883575995449422) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 891816086956720188) (lf 679987) (lf 679987))) (node (node (lf 4093878293) (lf 94567060422700) (lf 7674692301558441803812) (lf 4093878293)) (node (lf 1126003273486450858) (lf 1026915279752085548) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8389402715) (lf 139646433427546) (lf 8389402715) (lf 8389402715)) (node (lf 1139548161054703804) (lf 8191048000041778364428) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1237127) (lf 3309863) (lf 1044938477172916238) (lf 1237127)) (node (lf 3825606697) (lf 8926462042) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 1135006070465806388) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 1022401787874983958) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 3342681) (lf 1044923084546768918) (lf 1187857)) (node (lf 25841409253391) (lf 1035926877187244060) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491791) (lf 1026943867054456886) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 1022431475628900388) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797333) (lf 94566925828124) (lf 7969741125347505913888) (lf 2214797333)) (node (lf 103915996995749) (lf 131949449314332) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 8855446074954330406990) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 138003205521470) (lf 1728691) (lf 1728691))) (node (node (lf 122056529330318) (lf 1008901980485435399) (lf 8191201136722760400934) (lf 122056529330318)) (node (lf 11658617006051033448476) (lf 9372026947921477763116) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 69825364418639) (lf 1135032458745413732) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089185) (lf 1044925282898968588) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1253509) (lf 3424565) (lf 1044919785877618708) (lf 1253509)) (node (lf 3959808043) (lf 125353252028516) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 1130525562327777302) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879456909) (lf 3375461) (lf 846759197478977558) (lf 11879456909)) (node (lf 1450033) (lf 927843783054671900) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078722576) (lf 927843783860142138) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718415) (lf 1130525563401519142) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 113254932381701) (lf 7969840204539308245024) (lf 7969822190145161576596)) (node (lf 34638441930791) (lf 7896017206044386557996) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1135024762163773526) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 1022439175700070488) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476967587) (lf 1035926879268028468) (lf 7674692308155511570480) (lf 11476967587)) (node (lf 1432213954964701230) (lf 1144009971319881774) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 1044938477038698508) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3293461) (lf 6493947546356924235790) (lf 548883)) (node (lf 6641602578041397330052) (lf 102263641817146) (lf 1044949475107930168) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 9298122879135705120814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1022407284896333838) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3547567) (lf 792714902438805524) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 94564040146972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906513037) (lf 1135006070466347060) (lf 15906513037) (lf 15906513037)) (node (lf 1958115) (lf 738678306463055904) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 8191102050933888303130) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1008923970718318620) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 1008908579166224442) (lf 6107586627) (lf 6107586627)) (node (lf 132506789224625) (lf 1022425979412856888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1946378261) (lf 138547525812252) (lf 6936723459416915230756) (lf 1946378261)) (node (lf 34638710399003) (lf 9297996777246626889772) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509721) (lf 1080989262411497562) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 666609714825691148) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3326241) (lf 8191102044336818536462) (lf 172037)) (node (lf 127005338427555) (lf 1135020364721520718) (lf 127558247759934) (lf 127005338427555)) (node (lf 56630151028807) (lf 8855473078959908634670) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644005) (lf 1022407285298987028) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3260753) (lf 127553281441812) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1035923578652311580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 1008923970718318646) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389500973) (lf 1022435873407041568) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517546404981246148614) (lf 3391869) (lf 1044957169676173338) (lf 84023517546404981246148614)) (node (lf 33538930286643) (lf 1080987063388209180) (lf 33538930286643) (lf 33538930286643)) (node (lf 118761350267028) (lf 8855401038958056620110) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007267) (lf 1130517868296405052) (lf 2007267) (lf 2007267))) (node (node (lf 14966595739) (lf 94566926450732) (lf 999889283538468900) (lf 14966595739)) (node (lf 1126002723126591642) (lf 1144008871808548908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 191321466421276) (lf 8855473106447699329120) (lf 191321466421276) (lf 191321466421276)) (node (lf 14093884496544902529118) (lf 6936696424625011425292) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204817) (lf 3522861) (lf 7674728318260832927758) (lf 204817)) (node (lf 15637749927) (lf 138547525812314) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 8855274923874838855732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 1022408384944848918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957263) (lf 3473755) (lf 6936723451720333836310) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 1144013269854748700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 1135030259721961526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 127558583877668) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 95666571690012) (lf 792721499508572192) (lf 5972959257)) (node (lf 101716973625493) (lf 139646433427484) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1026933972792016974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 15571116094) (lf 8121131109) (lf 8121131109))) (node (node (lf 1297054836503805968) (lf 1135002772535476270) (lf 127554489401382) (lf 1297054836503805968)) (node (lf 139100906021045) (lf 810743594062610478) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321431) (lf 1135033558257041510) (lf 15101321431) (lf 15101321431)) (node (lf 139654890127584) (lf 6936768482219049484300) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1384593) (lf 3473719) (lf 6936696429023057936404) (lf 1384593)) (node (lf 11745468587) (lf 1144039658738401380) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1035926877187555380) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 1022407285701640218) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14027202705) (lf 3359079) (lf 1044938477709787158) (lf 14027202705)) (node (lf 62125695672337) (lf 1026922976333217820) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448465) (lf 963872580879171642) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 846773493613166640) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 9060433948) (lf 936836688792502304) (lf 50031738724379)) (node (lf 93696104730989123407855654) (lf 8855247897879028072492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 9298185951520720978006) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 5460875833932270125068) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013887651) (lf 1135006071070359604) (lf 936845484885524528) (lf 12013887651)) (node (lf 1548473) (lf 8264979110216524578862) (lf 1548473) (lf 1548473)) (node (lf 6510288929) (lf 1022407284762116108) (lf 6510288929) (lf 6510288929)) (node (lf 3326217) (lf 1044942875085275148) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 6493974567954688507918) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1080966174076698682) (lf 999902477678002236) (lf 8412526040113757855876)) (node (lf 1459221259480481796) (lf 1080959575597465646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876195) (lf 846754801915494414) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3260741) (lf 6936804515414115024916) (lf 13624369291)) (node (lf 103915728511147) (lf 1080958476085461020) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963874826322060) (lf 1008908577555300406) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1859787) (lf 1022413883174158368) (lf 1859787) (lf 1859787))) (node (node (lf 10182728842672787832836) (lf 3506547) (lf 1044931880908357658) (lf 10182728842672787832836)) (node (lf 1466419) (lf 117655797940252) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9298185936127558189114) (lf 1728707) (lf 1728707)) (node (lf 958563) (lf 999900278990553144) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 139647037456412) (lf 7969786163542802956324) (lf 18143888187405)) (node (lf 34638576050203) (lf 9298086849239174463532) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087635) (lf 1080990361923141722) (lf 6376087635) (lf 6376087635)) (node (lf 2072827) (lf 6051207673089068548108) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1220741) (lf 3227941) (lf 8191147080333092323342) (lf 1220741)) (node (lf 1035923583082487942) (lf 1135024762768031830) (lf 8191291225207982391364) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 9372026949020989390894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 846758100450377748) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961593105863934074886) (lf 3424599) (lf 1044943975133790228) (lf 9961593105863934074886)) (node (lf 8707709974640019669132) (lf 1144009971319816220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606508239) (lf 1135024762163740726) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177901) (lf 127558583844896) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429659287) (lf 3539325) (lf 738678303980027936) (lf 14429659287)) (node (lf 31339638464533) (lf 1080989262411497500) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915709076) (lf 1008919572671840334) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023651) (lf 1022439173821022268) (lf 2023651) (lf 2023651))) (node (node (lf 10403111055) (lf 810743599364210734) (lf 6936768496512700645414) (lf 10403111055)) (node (lf 68723570860085) (lf 9371954890327439704108) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034767) (lf 9372026976508780085344) (lf 53332690034767) (lf 53332690034767)) (node (lf 115457101795695841518534718) (lf 8191075021639542636556) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598041) (lf 3457327) (lf 5903633724897170210836) (lf 598041)) (node (lf 12416589993) (lf 1026943869269082208) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 8412643138097551884340) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022420479572934678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3277149) (lf 6936768487716607623190) (lf 3288604689)) (node (lf 96218744414351) (lf 6040240156) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 126451891093558) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735087) (lf 1022420480646676518) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393367) (lf 98965106622492) (lf 8191147090228696973344) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 9372026966613175435342) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 1022435875957178438) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297089471455625232) (lf 837768495663366196) (lf 6936804530807277813808) (lf 1297089471455625232)) (node (lf 16980091053) (lf 9297969756748374245422) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 9372081028500401651824) (lf 14967038159) (lf 14967038159)) (node (lf 3260675) (lf 8191147079233580695564) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646761) (lf 3309881) (lf 1044923084412551188) (lf 1646761)) (node (lf 11745452195) (lf 1135039056419192944) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1144013269855060020) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 1130504671874973722) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3539303) (lf 1044949472826228758) (lf 1812111379)) (node (lf 11216124826914660876304) (lf 1135009369000722460) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206729) (lf 9298122885732774887482) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792661942320) (lf 124806381420592) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404368996933625331722) (lf 125351036682245) (lf 7305793446681575456800) (lf 10404368996933625331722)) (node (lf 31339772813353) (lf 837764092583657516) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 9371981935014948159574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 6493893502061884063756) (lf 7986798647) (lf 7986798647))) (node (node (lf 88253503491431971867082756) (lf 113258623778870) (lf 8191291214212866113584) (lf 88253503491431971867082756)) (node (lf 1515697) (lf 9297996778346138517550) (lf 1515697) (lf 1515697)) (node (lf 123710025179345) (lf 1022418279878557708) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260685) (lf 5903624714399380570126) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204363) (lf 3162395) (lf 7674566188674247294990) (lf 1204363)) (node (lf 56628540203047) (lf 1135009369739460666) (lf 8191291220809935880252) (lf 56628540203047)) (node (lf 15369543875) (lf 8412724199592309817390) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 1022431474152505358) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3211591) (lf 846758097967349780) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 810743593928343580) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1144016568389681206) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 846764697520144416) (lf 1663147) (lf 1663147))) (node (node (lf 99516071190675) (lf 3408249) (lf 7674692296060883664922) (lf 99516071190675)) (node (lf 3691405347) (lf 125351037190172) (lf 3691405347) (lf 3691405347)) (node (lf 14564352197) (lf 9372026955618059157562) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 103360737296444) (lf 974931) (lf 974931))) (node (node (lf 2214830093) (lf 810742499986800684) (lf 828752495550857252) (lf 2214830093)) (node (lf 94905178115550791936065562) (lf 963864886311043116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107521051) (lf 131949449314394) (lf 6107521051) (lf 6107521051)) (node (lf 8389500989) (lf 5903651734897633214476) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 188423) (lf 3162407) (lf 846754799432466446) (lf 188423)) (node (lf 3288670247) (lf 123151745499141) (lf 1044953874765119568) (lf 3288670247)) (node (lf 127008023060679) (lf 837768490630168628) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012121219110) (lf 1022431474555158548) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11745222795) (lf 3211609) (lf 1044919786011836438) (lf 11745222795)) (node (lf 34637904994343) (lf 963869282075574300) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 131948912263222) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072813) (lf 846766896543399972) (lf 2072813) (lf 2072813))) (node (node (lf 1677910037) (lf 3441023) (lf 6789149504627947126816) (lf 1677910037)) (node (lf 93091568007182266614972436) (lf 1080990361923141660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587159) (lf 113257751461966) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 124807857881150) (lf 2056403) (lf 2056403))) (node (node (lf 87971266216078) (lf 837765197128482862) (lf 828753595062485030) (lf 87971266216078)) (node (lf 33538661785629) (lf 8855473077860397006892) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701903) (lf 9298194966416557129828) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148555360443678942) (lf 738667308863750156) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1253511) (lf 3244337) (lf 5903651739295679725588) (lf 1253511)) (node (lf 1400875) (lf 1144037459580928096) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 963869282344288308) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 1022431474689376278) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 3342687) (lf 6936804516513626652694) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 131948911968284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078771784) (lf 1144046255204073526) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194287) (lf 1022431475763118118) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877013) (lf 102258473926661) (lf 7969822190140798730272) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 9297942734051098345516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1008923970718351446) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 1130522267685158992) (lf 2007269) (lf 2007269))) (node (node (lf 1843361) (lf 98964972716084) (lf 1044936280431329328) (lf 1843361)) (node (lf 69823216705591) (lf 1008901980485500974) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 15571116155) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 846753699920838668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1812045835) (lf 3473723) (lf 7231862348601457147924) (lf 1812045835)) (node (lf 12550758539) (lf 1144052852743716988) (lf 12550758539) (lf 12550758539)) (node (lf 1663115) (lf 9298167918430513791028) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 1022425977399590938) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3457387) (lf 720660606935629850) (lf 10403094675)) (node (lf 132503030849709) (lf 1008919572671741980) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948497) (lf 1035930175722438714) (lf 16174948497) (lf 16174948497)) (node (lf 16175194289) (lf 1022435874480783408) (lf 16175194289) (lf 16175194289))) (node (node (lf 12550627467) (lf 126452897726492) (lf 8191246169420499304480) (lf 12550627467)) (node (lf 66524279119897) (lf 1080958476085542956) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 1144031961552978006) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 1044913188270882828) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517145063587) (lf 138547391594550) (lf 7674692312553558081592) (lf 99517145063587)) (node (lf 1597507) (lf 8486430111093989425198) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1022431474018287628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 7231790287708884205582) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p41293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e7e19d88ed91da242c434539d806a00e417f826f05654e6e42b887e9227248c2838912a73307d47605397847a3ba29bcd37900b54e5602d937901494e4e36d865291e723cc49188a68ff7242c47640b3807a24a43fd80b2a72300f4059538f8d9e18f29c6c1d7271722bc480882a8fd3246c3f4805aa71322cc0e8888d105d4cfe99f805aa70f1d4c355860f06ba0d6c0f983b10c4e1e849c2c8eb124624ca9c1c15700f14e062ab855f038d4dfe45e88139252204a9a6c1612699244649889110e514df6252854714454d560e8928ba6aa205a404c92b10111fce3f9928b05ed4dee5ba83b717214de69a787e69183230448d9377905207629bac86311ba200a9b8c0f50259352e3cc93711a5334a42da85b70b7234d2694cd291a9617046b64d298b86171469453718f324dc46c693739a6e171c6af53718f324db49b7cd690b76350a9b6c5bd0b7e349a0bdc17b0fe54dae22684d28a07140c03c536987c62fda9a4cc9d269233929b3c31b063a311a9b2c93f10db248c43653638eae4d86491891392261ca29afc93d067621964988864a6bb246c460535b904a4d6649487faa6af23049aac91b10514ce69aa93391acd4d562e185c71a814d4e47a887ea6a30f7467248b98eea153445c863ca69f24ac3f9534d81d601e29a5c3df26930f845f2534781da01e273ec16f1cf94d163f9892b1029296601f88150259295e52b8a5900f14d0e43d886a8fd7016c3f588c2a67f4cfc3f4534191824cfe48d88ac94df01141724837923620da536ca6d14de01e299ec0e300f14cee0b28078a6731714699533786260c4403c533585fe4cce36f82e08a6f090c0fb452f8a5e1cc429b5331881a1024296532f86520c9c971532d8f2a0f7c47148b7924622da995c6c90b861dc4975532981de01e2441c88f11054c9e17d82dca5870bec17048f5921623d249cc79507be4b0a3d8c93910f21e443d8872107314c96936892ca58b184496253238ede1b3c3d75321886618f298fc733064e14b420e802aa63b13b4266531b88f6124a98cc46d00f1207e494881ea62f20ac98ac7eb00b521d6414891b10e94c4e12a866c90ef237443b454f8a12153a982c58926094c46326866aa61f1b243d748ff91fe1a0a497c6df05b91f763ee892e8fc71f8c49687a0a61b1e6c13c83aaa61709e435043af8f3609e437487bf0e760eba984c0c3099d4c1e2148492a60b14542ba53038e661d1c29853018afa14c2464c93b11911ed63c887b4a5ff1b543da47a78f361e9a471c7730f651f7e3ef88e2a5fb1d6c29852fb8a2e146401552f98f361efa2bcc79b075d15ce2bc87390ae54bde36b87910ee60f8c3d852f58906120401552f38f221dbc36787b08c87184432152f18c321b8c223877f0cad4bbe23d92d8a5db186430e8232a5d7492c3d748f98fc623e434152e98d0624b449d88f891a31f7c46852e78b2601e2972c93111954b8e23f847d005549a693488caa5c34b2c49f52df8c36187401552dd8ee2171c3d752db925e24c448252c9a48a240a428c6a925921bcc428893b12054b663619298a5af1b2496ac7910f614b4e35d86a0a5a307b411c52cf81864b3613c82e090b34af449c47e18fc2216242ac8552597248c47952c984c20ba416652c7927e1eba47dc8fb0d054b162198642917323d448588b8a5870c741cc52c184ce0c741d047af8f221eba95fc4d50de14af649d892c90af242c42b52bb84621b9411a52b9809208c43729276a56f00d495781268fd724043f546478812112a16ac0490c8e0b541194361807209240f2821286af0d5c3998360815b00d415280aca56b051c07b811503a64ace404817b9256209a0bcc17b000e05e2958c0d1039d4abe08181010e914ab619083a6a5571cec3a385708aa7154c2ac8748a55345641239160a54f00dc0ae80788ad3193423385688c9f186432786a0a54b1d841ad52a383ca0842950c35b06ae1d8412a866aa53f1d8c1ad517b8096102c23d8448a2f345ec22d9186a2ef45dc22b845522f145de8be845b22ed4a7675484571d554a6e0f5828088a3114425e844f089a12c42048492897b1184231849288a312f422852998f3609cc350529782ca11cc94952958dc611ec3504569809215a2949c049049a01e2948c0ff024d4a3e1238380a51b03fc0ae8126a4f7090c0048001050e07dc93d82f0a51724ac42e4569846a00a422645638ad2158c3a452898096119c03c5287806a4a0a942c2a724f94a0e07f834f024d4a0693e86c3056149fe238870b0cd949f601a80aca4f7217441ac92b106949de1249276a4f3002400081f70d5a07ea93bc04903ca08d293ac049049608da44ec929113949ce27b8078a4e311c403c526f8dd6134a936c93b10f149ae3c8831d0ee60e8492c87b0a4d31f7449e5267888200aa932c79b04e60f2c1d5439d8f220f8436b82670f6a49641ce46298c1e1d5c3568628a4c70c841af46338c2e18ca3d3c3a907561ccc34687a6a4c3107c015525f8c2e10a431c525d8eaa1abc1e087a0a4b71e443d987b50e2a19c43d05259927a21ee498887aa4af0c6c1cc52558f2e1e9a314c1f50c51494e3cb875b0d7e1e9a928c3bd167d493e236866ca49b1fec49488aaa4971a0c49e88fb926223ea924c31d073d491e1938234a48b24ec49c46678eb61e9a228c40b08a1199633280770ccd) (q (ReplayFast.packedGroup 6 0x50f610f91c4a87714542985439883a14b2a1bc32106b54fc69f887bea86b0aa43505433841a1af431c5431879e4952a17c31b073d50b61ba8786a85709cc1d3542986421d2299fd33f09c5509e139941aa84b09f4a11c27f25f55086045927ca83f0804158541d888e1322a0dc3c92559506644788aca82f008419554158afa1e0a42cc8590f41504e3728650a82307a4107540f88121122a06c6e10ef611942398650a8171b843bd86570ca2093c33754098a2a14b2a03c24f04615016209889b00b5500e3a78624a803246c9ffc78327fb22bc48e44258d76109431953fb922224f29fcc27905c94fde1ba8358a7eb096c33453f384e60eb29f8c69507554fbe17082e304ee08d29f6c8630fcd4fae0ae8126a7d309e41d353e78c2e10a429993d7a55e049a9d5c7e710c60bd29d2c20d06b14e56214852ca71f1f4c3fe5387885214542c4875f0a594dc6275936b88f64c1e35d930686070c0c1808078a69b1aec3af84290c654cae2ab8594a64310ac31e531f84b219a2960c30b060e01e295bc57f0f054ad613383a0a5070964336526b8b5a2b7a453c8a7116e153292bc26111d5132e34984caa4931024226493b86524c7a498c02d272924ae3c7938692531e44995401980324daa45cc6111171214617488509247056c95b492183064ad248dc77526411146025845092330f7c93549178c224f5a43cc19910f124563ca9256921f00fc9b8490b8c224e3a484c6b72755240635b93a491ff095c9a64537806214da47ec3dd2581238e3c888e291df057494146418c221902312c60f0c49045601781148c7b184431e41fd806207f20fcc03103f107ee01881fa83ef00c40fb44178066105a209c033082510560198414814300b405040a3805a028a04ec02d0139027e016809e814b00b4052412f807e04ba096c03f025904c601f8130825700fc0954119805e0462058c03d016102d601e80b4817300f405c40b7807a02da111c04104450896020822484430104110411d805e047220cc0330831089e0208226823700bc08d4117805e045a474c795249110de02184368873010c21c4435808610d221dc04308751ece3c887b28c7f184431f48e5926223a23f6c93b0fd9078e49d81e2915f24ec47747d792021f5a44bc901112d211648088449073240441c47f792021fda430c90110c1200648088009147240445748a19202228a289c91b0a251f5648d87d4912b246c44a48439236210a40bc91b102d202e48d880a911f246c4504871911e21c2427c88f109d22ee47288ba91d7242c47f48df9216242246ec9231241219e491886691b3248c475488d911a237a463c88d11b1226e446889a916b223446348b3911a22ca452c88d1149222e46e888a910b2374442486391ba218a423c8dd108d20ee46e883a8fa724ac3e948939256224a410c92b10411f4649487d0910f24a4443483f925220fa394c9190e5120c648b87288fdf245439447ed921e1ca2341c8fd0d05144e45a851283c720c40f1405b8fde016a3f3c7ed00b51f963f3805a8fb71f9402d40138fb6004a3ebc7d700251f663ec80128fab1f5400947d38fa6004a9f2c93d119724c446585a4a5ff1e4497f43998f2a0e621d0c79507410e6e3ca839a873f1e541cf47b78f221eda2d2c7930b49189e3078626a7a7012c9e953d580964f529dfc61b277d4e4e30c9392a77b13b49de52bd8d6a4af299ac26f26694b4602492d085ab092c16a52b984924ae295dc049257502b607380ac8ccf1e5c33346478096191a967c6eb259d4b7636a92dca55b1e6c95652a384924a8a946c037251915a61278568a52300dc948528782ba4a1a93fc25b24fd08c60248230846701241194235809208d211cc04904711136025844c8897012c225444980961122227c04b089d1efe3cc87be846f012411b421180720842923c049248d07c630e81f0881f186c2074127806e049a062c0450189195e30c86568277011c09d46358c2e18d231bc6170c6d195630c86548ca7186432946518c321942107c039041d085e01c8216842700e41094215807208521d3c79b074d0ea63cd83a887571e6c1d543ad8f360eb292ec78f24b918e630b8638a79f1e3c9e753cb8f1e4f2a9cec6b727394bb602492ec8fa31f4400953e381261a829f0c749021e4f6a9efc69904fe09f43a493dd8a36147401553db8d321a5c04c92dea7b346dc8eb836b21ad4f5e367863ea7ab12b49e9c40b08954f46022804905bd4f3e3c987951a094f3635681f5051d4f2e3c987911b514f069e293c0a7931b5c3678c30a6d7008c241936aa78f145429953c58b7e4f0e2dc8d40a78335242e28d8aa77f1194235840ea77b1b749ddc47b099d4ee60cd819f1f2142ae7d881a520e142a67fe90ab094a42a29dbd16d203212948b747e38f1e1f8a9dad24511cd4ece1f083dd14054ec64d0899907ba268a9d6c6110da61ddc9d653af8ea6099c9d4c3e127514eb610f863ea7570c3415c53a98dae1ec63c787b090ab215416653a78ea61aac3d0c78f0f414e9618682730565463e8ce90cb06d6463a426c90b10994af601a803b09f6127292bc26724ad3efe01b803500723efa3d8c7a1257a1ec2454c90b11514e8e2e187aea74321e47d7818b21f921e60c181971f451f8e3f188788aab15543a451378f2a099c1ee83989f7f41f489b81971f7d) (ReplayFast.packedGroup 6 0x23743c154d984e209d4a6c55b99106251496a525f8ebe497aadbd5830c4d56d61068786ab671f2c55a485d81a60bc404e934f10b956c6ac18782ab5f1e0cad6d3fd0c7956ae96a867b073156a63c295a791ba241aac2c90b155d212647c8848aadf23ac3f7556b84aa085a97fc3190fd90836ac28ab5041a1f2c55548a9915212aa106d2ff041a1f0c55b543184c60e6297fd58515691e7e17386f2841b1d2cac28ab50d7e2acc3a7820d24be2ab2106c74b0e9a1d3c3a88ab5155a2a7c35c820d15061e7ca188aa28f3f098c97f8aa90e361c542dc87b3127a21ec1cc879f07414bfe1ef8aa0a4971b243b3924a8f3f0ec43cf92531569492eab592d48f3f0e3c1c9838b0f3e0edcab78a9f25fe492c55252ffaafa2aa455685a70b3e183c55584eb03be174430587cd0f8e16245588ab712522a9a925c7952afa2aa455685a708ee183c555924b0f8e2ada925c6d524964bfa1c8c93d0fba4b9449f878f076225344a785070e8e14545538aa90ee2171c23b85a502d24fcc54f9423154655bc1c8957d26c2183c55654238e8e5534a1183aca7e70ec41db925d15464fcc54152ffa5fe56962e28aa8ab4313ac98d544fa89e4e9c1e283c3077a16acad08becab47107420755a197a6509c5ac53f7928224fc3fd88dd0c4e1e140f993f6aafb1d8cabe559f8e760d62aced57b1281566e21486bb0c720d4c29a559986a614baa27c6a70b56513c3d0874d1831513e2d583c507862f4c609876108521aeca278b58ab2f1cec1d655958c6214caac9c20d0d7a0ac2ac8c5ad2b01563e4728904ab1b532c49f558b8c4e5626ac18784ab0f14542ca55858e9a2acaac1c8e5123d56062d38aa8aaff1bc42f68782a9271feca49557d841a1af492f490d909e2432abdc8df0de555e63b98aa0aaef49143d755758eaa0edc3d05573a5921ebaab8c429155955be55183bb150555b62148534a8bb1af4a2e54738f3651caab5d2c90de155a69d6821f11ee21c41b955678326537aab2c025003e04d4a5a54a5859208828bdc44d089245eca5255638276558608481070e91557e23d86eb28ed557621a955b914a2012aacc0cf013e1fd444784a50869555e13b9555845e554e37282dcaaa355043ed449d81ea046224ac49d0d161252aa7c0d927121382aa6c32704fa0eb2aa5c1150702552643b880eaa8f115420081172a3a104aaa2c2d928ed550e06c9376aa83204c095553f8c8a1314225553d8c921574226553b81a200b401f80f50fca2024a9b55398d1a1a7c24c5537832e045aa9ac0f70306045a460c8c10b0954ce239866b0c7219b4358866aaa631d8431c552f914a2072268c4010825132e26584d0aa5b1b843df552b8cda54a60398594aa4f01b42ca552581d21412a91c12b001a08829ddc6e72775548639587390a61547e3428693093151de3619476aa3b226c408551b82c61652a8cc07700de1412a8bc68b0d3e0ac2a8ac38507f9544e243848f0d4154460a580f50a8e04baa87c51f0a4a1d22a86c4b50189542e085808907460602a84c8f50fdd541e1928388aa0b180c2ca550382161d22a80c0f5022d53fe08b94a7121d53f60f48212a9f70d2c093435584aa0094957835529f318bc10954f7849208c2a7ac6310cdd07de02b805300b207dc41d880f0ff20454003809ca9df015c0298009001a53baa79c55f027553c6324866aa9df0274a76d49d022d236e40088daa9d70f5c33354e9896215ac22454e78896196428254e58b365352a71c83b101d53861b581e10449537e03e9391013e53769a787fca9b70454a53812ca68b4d1404f54d9864a00aaa6bc70b0a09535607c8177025a205c411471d8e3a1c94a69d2d529a349641cc5267a7ba52d42b8813924cd533e1288212a99b0504a5c80f90ffe205c096531980764c62007d31500b62064452812f001e10d2a65c8dd0f0915363b5857f0b6a1532a64d223243a17ac8b354c78ec64bec29954c58eda1dac65b54c38fda24729c2d3850c4953063908398a97f3ce42f38f2ea97b03e409554bb819a032c8a954b981024e4283fc0d9019e405a272c02f006600c483f44df89be014c27254b788be3d92a5ad3dd0ae952ce3b792f325c2242a924c461249152c646e893ea95f07840fb54ad85420842a55c03b006a125aa54c2730755529e4048814a94b1b8c35054a38dae1edaa50c3790679527e39d8578a93b1fdc406549b84f215e2a4cc7670f654f7e9ef83a6a92f0c641b854958ec61d22a49c1f30c4d5246371877f088e1942a47c4730cdd52360fa87570c4d522e18c9360a9131a041d05487876e2452a42c3cb2855520e44287d8a9031da49b0547f877a0edc564547d84de0ad2a3dc26f05c151e63b08748a8ef09bc350547583ea0ceaa39c32127be4ab2a38c61f082951be1d18748a8db4bd435053a58ec24e92a35d3df075951a61de8b4aa8cf13ac23d941d8dc65072a32c7610c65518e043802aa8c31ba43df545f8dae30ba6eac7730eda3752a2ec20d0c69516e1bc8c8ca8b34b849d654578efe194aa2ac6110eee4d82a29c3210751495e36c9256a8a309fc1d5544f841a18e2a26c2792835512e3f6892ca62f4c5c0e754498c1e1d4c9b054478fd21ffaa22c69f0569510e18e839a989f313c64583b51a39313e1e183bd189d51061268236a87f50fc1e183bf178950fe64583c516dd))) (q (ReplayFast.packedGroup 6 0x1a82b54c0f7031e551ab53c45311221342b52c54702595a8e07b833702295a8614480a0ace70904b3954f588da53d29abd3570b0918be3178360ad3f1f9cb4ec87707015a6e122836907015a6601180c4ad2f130c2245695847a07840fd54ff827e03d40c794fead27529c08b400591424c540028434ac3f035cb0f56918a0a5a3e35a849a85a3024416880c4ad1b066cb45c1d12566045ab44c4610986503a938c0ef24e15a1e169823300420312b42c47128e219a2b41c03308ba4c52b40c081016121e643c8f83030e3e32b3fc5471cd1239631388e511e159f67a285f31e8159ee04792deacf31a64b3c5665acca3af478483391c69387e0658e1eacf30adca6782b4acef04fcb3ac0f5025559ce1b38380a72f4e5c7675671867252bab37c70d0cc959b698a966b901a045ab34c039006a0adab33c6990e8a185c30e872f056a0ac4b0a9666a99f185c30e94ceaccf0d6c1095665acca38e41998e2eaccb0cd419b8ec0acc7598c0cc81871c51598e71c81831cf5597eb2f87e4acc3034406c8dfeacbf202408e565d8d821cbc1eb9254ac8f0d3cb23565b9eca17cc7b55659810e0312b2bd5a70de55956782823f1dd1255e2328956aca7594c7ae85e91ec1594e2f985eb1ecd594638793f4ac9f23ac43f839eac9b0b04712564b8d4a492a9bfc12d26fe1612a0cc5412831580e0a99602ac934d64058417b82f6074299fc4a3267d591e30b861d2c3559160a0812cac87225c40c5641808600fc72e563f803e049ab1ec7370e86186430d85770aea12c4225563b88e619aab1cc0bd099d58de2f885ef1eb958d630b861d04aa084a4abc6190c36155c226495392a6255c03c5633929a253c03c563186d6392ab0ac0372c2958be7678e45066e3c72b16c46f2a4e1412b15c05b11361062b14c93d10f60e6ab13ceb70312066cb0b8e8b1c8a589602f9290ac47066c0cf8de0ac4358846f5818903363794af08de0ac43067c0c981a51cd6578471656178312585ab0fc7e92bf94fb69f682f0ac3b20fc3ed561b84a6084a9b9c7a91a524dcab0cce9d1d220cdc7164e659eb23d9c2a38e64ac2f3a2c0cd819f1c8a381cb0ac0ff01124b7ab09c6170c3201d40398668ac2303bc282560f8d921d9c96a545d8ec25172b06c5c30b7233c2b05ccef0b7a33ea988c46726211fae3f58584a833117c2f384a3086a506427056098d0a1a34170560783da0caab02c6bd0c6553ce0ac94f2ac0703f409356018a3204ea988c24f262157fe2b3856f0e9157f641481d6abf7093411a55f981fa57de0a9813aabeb079410755f381ce49f2af8c2c9236d1536284854cabdf0c9caf6c27d074d57ae0ad8126abd3195ca038650abcf18e412a8632abcb1aec20f8638abc71b0c15b55e182be4a42aefcfe523560a248f555dd81ce03bc24b55db8d6a13fcaecc0e50931106e35a84f90836125a384c71107f91c0638487010d41575e0238045039157560b495d38a121692ae8c77325a955deabb891cab9f1dfca3955cd804a084aae5c75f2729571630c877f292956d60889300a92b1454a4a55a590b21eba1c8c39115621f34ae28aaa9237184448d55858dce176c97c557991ba18f43c1842b0afa15c21c8caa907222adc3e187c7156a169c5555401804a08c29d1c3a32a1d438e3bd952c9e2f1b2c3089400953f22bc4964a83926a237c37846258afa15d21c8caa9072255e4ae28aab0f962ad435386c9041a56143d083b108f6189455387710a7e3c5c55786190dc64b64541925d153e0c8455990e326e22ab2871c7cb156a1a9c10693f69e2f1b24ae28aab0f962ad4abc8391041a1a9cac28625154e14fc49f88dd12821fec49e85090ee21e841d88791129a253c30890e312220c5c78b852d284a0e9a312c5cd0c4a162446c89072745561636495c5155624b4922853f154e55e449a87fb0c4955c6223877f0ae14e8e36487cb156a1a9c0ef95c88c4b1f2c55a86a7041a14542c4852d0822189229fc77127450e46ae28aab0f962ad435386c9154a569429f8ab30f962ad410687670f5e24f43ee87a1041a0e4229fcaa52ae214fa9bbc7e926ed55c6ae28aab0bf2571455587cb156a1a9cabc95a50d9214b455987670f5e25043fd8f16a7e71af415a453fab8a2aac3e58ab50d4e55e455295a50a7e2abc3b79323128224fc3fd88dd21c63c5c29650e3841a15f43c18ab29e2f104410686258c4a55c229fd5c515561f2c55a86a72af22a94ad28791041a5614553877125ba24fc49e88dd0fba1e84ada873b15422accae585310a5a573454f831927e60de494692910f0e3c5c0a993610a7e438aae6c6a7041a24f43ee87a1076208349fb9570ab97083449f88dd282956d6ae28aab0f962ad43538aa50d9255e4ac28aa725ba24fc46e894111be1dc430c879b0e922a841908329153e572c2be8ab306f256d2ae5c531024e056cae4d2bf0c15561630c879b0efe1d2419083290b1215d42988153024d55e6abc95cb0b661cc439595c515561f2c55a95c92b4a2a9455485c3154e16242b8842b088e5612ae4c6a7041a23c447a88e50fba2494ae455cbab8a2aac3e58ab50d4e1b2410695790f5e250449f893d0ff623743ee95c98f4208343b1875f15662a7c55687852b8f0ccc31355c5ab222ad4ae1c3cd24a557063ac9254a52b186494a55bf88221892adec93f2b77) (q (ReplayFast.packedGroup 6 0x3bd4063928902c2453406880d901963f3c8f39031053a54fca895685a542187c8468ef51de251c48f294f123c604fc196849d101a225c20c52a1a8e24794233908d027e00fc094802f06aa03cc0128213065a0c9424e8807101a204c98a9685254219349ec812aad0b00540639289004a084c23380271de23bd40b0914d0cd60364065864923ce40c41a884b50a3a1122a63c01f0036005401294c6a9e3119c00f801b002a009431892fb04260c943b194f10e9151c6846801f00360054012951128e247a4b4291e30c624becb948212ae0303548f35685827e03cc01284012c86127419682130c3e1054a838890ac8703cc403950790265a92a38d51128e2423401284732a0e478cb5496852c86084ab54c01b002a031c03c816523ae5a9e1b491e0ad0b187c200813f007e00bc1aa805b11361052a88c45908aa47a4a8391e2a8e3423409f803f005e0d54a8891e908e6541c8f184012d0a152c8f596a700b6226ca3880252e02084ab53c01b002a031c03c8163229a032c81881bb2d524442b42c40108e600fc1aa80f30036005409796a7102a206431d8893262a031c03c8163229a03648f3870b2d095c0684695112c8647a2b53c12f2a5e10e2b21c32508e63bd43b1835b2e2257143355507804a18c410983252a0e4a7aa88c13f01e60094a8888151012590c8f1863104260cb408c5643aa222054404813f2c86127430f832d0425565623696a723c50d56012823b00b25c0486b959523ae09148c991ed2e42119c239846d23ca47a48f18355211a5c5419683770426187cb214355ab2a475c8f68245232609048db823b004a3bc477a8354ae4356548eb91ed048a464c12091b7047600947788ef52e420d56b918354ac871004a88964308295c960b184baae435654b908325253d5c8600d8015004a007c97d908d2b2a475c8f68245232609048db823b042653e43188533046a5b84aca91d7048a464c8f6863123c6187c00d8015004a007c97d8241236e01647788ef50c76193432591e50e92100408584152222224444d889d102210e4a9a85392a364532acad1ed00360054012801f25f608ec0138ef11dea5c84846972523ca119cb8e91b7047a464cb95876306a21924a9e95950cd55caeb8f821329f25652b90c1232e415c96b8090d704765c94196971f23d2151c11d805900aa0144b8f91e9071205848a685ef26ad5c96088970121ae015411d80f30232201c409972523c6541cb5291e8ae531d8c298550788da3bd40b297110a4a5c7ca83835f2b8a5c9e318866aae4b5c04b8a90d6ae47192c11a571580aa127440688972e295c860ae8388ae3f05941c456ad88725ab420a571d8c9a08d29abd35703ad5c6e2f985e923ce47acb8cc46309621122b8bc231236d5c5602c84d0ae27062cb7e571182ca5c3e239970dadc21652b84c20f2c0a084ab80c23b2e12475c0ab970107115c2e2a081b323d55c2611d80251de23bd41208245236e464c8f682350c965584317c7630c5d5c160c1914cae03055c8f6832d01fa42340829111047603cc00d80152e025c1403c81dd22995c1e072927cae0b01540288183022a2024b81c827039d5c0602c805501e6119c23691e523c60464406889709a1236e08480252ac20d44a7c45cb819e129c2f1859b2722236c2e556ff81aa027ab7ec07f013d5bb60a396ec8bab1df42ea96aaadf7115c21a535582824d5409656f984b601e2b7bc877103559d609f96932ce95bd62358078ade701f40649390ade3119422456e1adc217e48f556ef904e0762b76c0f52d195bae082813aadcb10042a58434adc3181c8a696e101b25bb2b70d6e10c0e4534b7585df2dca0742b70d6e10c0e45342c996eeadcb5b84303914d0b265b94b77c19f0312066c7e79111211a03fc044929124fa0604190942aadcb5b94b76c60323cd5b9e12a9288adcb209c404882526b21624303914d2dd616442ef96e523c6149c84681172a6a001c07a91112d86435c0db9030adcb20ac45188271126116caa784132db2127c1ff844923c95b86303914d2dd6177c06396e501ba038c7e791e7033e0744413934f013e001cb46908d0a4e478c22d934f11265b82b72c0c70c0e45342ef90312dca03a48f384a72dce066c846852723c6116c27088ad115622549ac841300164e42b73d6eb0c0e45342ef96e72722001cb46954f211a116c29391e2add7181c8a685890b26051c0a0908d21ae5ba607e813aadcf20149ac88b3104a5b9c27056e58c0e453481880c70b2216242ef8fcf01e2067c03e84f32dca12a48f28449281e0ffc8f1809f0fea4d3c44a882708265b9e02b81d0adcb181c8a6819f29bd5b8e23786050b295b860cf84130016027ab6fc08925015b7600a801b00f15b6e0f4832a86a30d441a18748adb3115c25184e0adaf052419a928f2a93552408e56d5807e4c5ab69c91111e2190ab68c46f0962155c22456cf800e027ab66c04308025012b65c343042554d60a39534ad9304340c056c7869a4a32b62c08b011a1a82b61c4a727215b0616480b0abeb0924afa56bf9052073ab5ec4a5272159b6017966cad7700bc0a5845f2cd95ae65778ac5076e2ceab5bc07d01415ad606e927cad6714542bd44bb806a039403c44af895e12ec35056b188aa100421a96af88265ab6449889ead571b9c3df44c58e9a1e8225fc4bf098a) (ReplayFast.packedGroup 6 0x4a964488412a543032c0de9030a2f706f481880cb0366453244bd1e701b2033c44b914c91b7118c25a8448912f06c4818462b8ad6161e2c384630c56479a316c8a500b518ae06c914d0c3f033c0da90308b0f1124258969723ce033c8184133826647b2256d3452c8910662f881d0857346dc1b691e0826b11940b185570bf61652099d08d003604d409981470296453425691e8826704d495282b90266464c846802f06aa03cc00d8015083247a4239858700f25c3406380dd01d214e481891e72d26243c86b81050abe44448f2808108ae511cb5e458781e605640b290d723ae0cdc08a880f10ee45ea20cc135254a0ae4846835501e6005408b8807101a20fc44b862b0b0e478c22e968309a2106420991e50c3e00442339289262219ac8db863b0446089415d862d229a032c06c903123ce12d4b2c462d82aa05849ec462b86aa03cc06380e92d76479a2c3c0f3022e204445a92a506aa006c24691e72d76117c06785ed018e036481885852632453429c815521ae15142a391eb2d12479209ad08d05724a947e785870c5647a40a592a101e6045c406872b06aa009c46d813528f259b4b5d968308b2479c8f191e50c5a1124276866ea8f35b748f4814b01a20354064914d23ce40c40aa947929ce4792950c35501e6114c23897012cd904d629c8fcf057203cc84685870c5647a40a58117100e204c46d96dd026a04b486b48db81e6052c08b880d254a0d5406396bb2d06479c8f1862d09fe19ba315d2a506aa03cc00d801508e614948f188db21ae04fc08b880710264a8403c970d018e14e4b36845b23ce18acb22914ca54304fc1aa8163254245348f284552a75236e23992a506aa03cc00d801502b201e406388db2cda11548f294718abe5c3246dc105222201fc00a84730036056403c8057028e05248a691d70c56037cb8891e7206214e42af91e5080255622c3d08d1de23bd42c3813f0296052486b91e923ae51c4ab045879f9e0ae484680f300360054013811711b6031c06880d5019245348f3903108e218ac03c91e902aa539c8f284b50b0e51e2a73d64321ad51e600d8015004e12d422481b52ac9236e7e782b9211a04cc8c992a501e60d54b368453022e203c43b880d0fee006c00a80271de23bd404f807f00fa44448188105021a042c86b874911b647a4a9e91e508ae479c071807902ca475c19b917bad36478246dc0f306aa59b42298117004e5aecb2191e723ca12d42c3c649089512b623997248573423415c819b22990ae684684ad0b0e435c09988db034a3f3a157c2af0d1a0ae246dc13f23260d54079801f0036009425d80e524fa0584940828323ae09bc19b8119101a20e4a5797168b0f006c08291110306062c8a68fcf02aa12ea256c45308ce11c4239846d23ca479c8f491e30296161c86b8105095a5c14888458788e647a40a5846723ca03cca839594895b00bc1aa81b10b0e40c2099d08d095a435c0829111031e04ca2c3c0cf2d9904ce84684ad21ae236c9528133229a05542c3835501e600548bd966d23c6031c944954723c9236e7788ef5029605248f491d711b651c62b09710a54b0094a38517b895a435c099914d02aa161c846835501e6006c7788ef529e24c648f280c7008659b2099c4ad21ae006c00a917b254a479c238813300f151c6021804123ca5c748db52a5895a435c0829111211a0364a3891e902b211cc952547181b2060c0a380f328e145ee84684ad21ae04148888183028e161c079807100da031c8bd91e7254a47a4a38c5f32d154a9684684ad21ae04148888183028e161c1aa80f32dc259b42ca80430abe47928bdc0c7020a44440c1814706aa03cc0719031007a59b22c3c4ad21ae009c7788ef508a654448f294f123c6117422d91e923ce05642af96dd089213cc2ca44ada11a0d54079801f002a009c7788ef5025204fca3891e508ce53c48f1858708ba116c8f491e72da247ac315914d254a4a240b292a11036211c2569031096a112c062863b0c9a0aec8db93d9044d12b609f845d23d20054079802708b6479cb6891eb08ce18ac8a692a525124a8440c8801102a54f402980251de23bd48bd8fcf091e539c24f84ad096652e43509111053a0434085820f28f20842a73c0152512119c01280270892112c2c7864529ce0844a9fc29d2a2545ee03e917aa54b116c8f38053027e038c07490311f9e065c03e917b104e1ff440a81d1272216ecb22517b832e014c9a7809e8c57058c07696dc8b0f51c48f28467211a04fc01f802f06aa006c01280270b0e54f4315806d018e1f6c3f488130fea54fc8bd914d0976037c7e790312d6e0a0c1078211064a4a92a9fc01f003600540128ef11dea5c449ee8351071118ae233813f007e00bc1aa8015004a009c944816523ae4a8440d881910ee4c54b54862b04260cb41c052a182c645340b2917b81e604a4b22812b0a7215a49ec462b82c6453423380d90196479c81884b50892163ca7345879dea3bc4a3891e529e2478c846802523d24a8430f9685041e54fc8eb962b0c56187c233813f007e00bc1aa80f3003e009c7788ef508322244449889b102622fc3f28811093a5c5414e917b0a7204bc1bc8586ae2b3f3c15a80d5019209bc8f3950d206158ae09f803f005e0d54063962aaa7f0094107861f027e00fc01783552c56119c00a80271de2)))) (q (q (ReplayFast.packedGroup 6 0x187e08190d7020a44440409345019645340d991eb23c212a4164861f01720044aae53458206435c08291110102010c0a580fd211a00bc1aa87e90ffe5b048f0525f8206435c07e908d020a063c888461f8086052c08190d701fa42340178105222204cc0378355003e187c21a840123da478c12a825b2326475c11393150fce203441d96a328f2062c7e74227819e0324113461f8206435c08291110102010c0a580fd211a00bc1aa80f3113e22743e987db0802033c06491e3044f479c2468fce8297040c86b80fd211a04cc0398077029647a409c970c820704cc0398077020614e411381450b0d089e081813300ee14e403982270b0f5c348f442b9821a540a113c1030a7200fc099807706aa03cc01385470a8a47948f584490b0e12c48f3845f044e444407f908d005e4c5440c812b0c3e093415c488d834a200603e888c8c3f475c081854523d6151c8f28027026601dc29c84490962479c22f8355007e161c113911101fe42340179315103203ccb53812a844f040c2a291eb0a8e4794013813300ee14e422484b123ce117cb4b9031093e161c01f812906aa03cca5c87ff102e1fa409580312326094c12493d88207187c11391e9028a03cc096881b108e040c099835523c20da48f6824f04aa1c2c8db919303c2089431d85c98cca12b635d925e844f12b48a681030c0a04cc03982272dc6175ca83422781e617248eb8143026604b440c8801103621dc4239345206204a403b8355004e47aca66908d23c20da41c08337232609248db94a50592002405c8227093e12a431d844b23c9533607f81c8a68b17248eb84ad229a040c302813300e63bc477a81ad036a44448f091eb06d25b8ca7f908d0a4e14a48f192af0b361df42ae8cb9198a47942df96b0911b032404f4103a3ce040c0a1861fa3ae1726099825b23d9040e01f835501e6009ca66908d0202040ca2385c9025a206440e9345116a478c29391e90bda16122e4c0f3019e40c406a8fcf299a4234256914d025a2074446861f23d603fc888953b093e1722a9dc13300de007c93e965904de4a0412a91ecaa23128cb7d54e5849e47b2a66c13301e6243c40a880923da095412d919323ae0cdc08c45c98bc6166c2e45479866e52bc141927c895b12b488880ff211a0504079819b2d265912256c14101e6591440c8813114220942569031031251e48f394cd00a6544424f84b9096a47ac8f2843500165392a88c1412a22074aa97c1e1044154462ef81332a0f546438591eca99b51e48f3803f028203ccb228819031212b48188815269e04cc03b8355004e4d542ef94cd23c600cc98a845523ca47b425a844b0cbe5462a66c48d2dfa3f3aa3cc0f3031203642f89354a68b00cc22d9314895b062406594cd093e03ccb22881910022054449934f026601dc01393552a7647ac25691e50892155c2f791e8895b0204a7391e7013e3f3c24691e308021154209413381e604cc07f80fd2222435c9a2914d28f2479ca88903101960204a97950723d200540748fcf030a12b40af85392e1954ee04080cb02825334a6a85b726a9541ea979345229a5444818813301fa435c07f91112a0e4794065814101e6009c0c485ef03a24d54412853926b2112424f94b8aa0f4d148a695112062032ca3c91e7026603f486b8141007e0d5407996a508b2206498a9683005a478c7e780e92a0d54be9a2914d2a2240c4065947923ce04cc07e90d7028200fc1aa80f308c611bc23491e523d2478cb52968310315446a3c91e702663bc477a80e32a0e478c00a91e92a223f3ca978815112654ec8f284012a7b1174209553b81c6007c0138463096a112cb2c84870dca51dc93e552f826651e48f380e3002a47a407e90d7268a45340a080f3004e04b4b5285390a8a47948f584632d2d5446099947923ce00548f4950723c603f486b9345229a050407f9111007e0d54079802701a20614a8881d12d06206409696a50a725c6c8f24015803600540af846f00f15446a8391e3006604cc07e90d7268a45340a0803f06aa20a441587e92d06114c8f4815f2db9541ea3c91e7026603f486b9345229a050407f91112a0e47a40c485ef091a3f3c068807f02f6027aa83c01b002a057cb7a5479a8f247b2a78c46500f1539e04096bca8f3009c09981010206511c9a2914d01b203f486b8141007e0d5407994e70fb6204ca3c812d23ca14e4b5291e902be5c3aa73c133004a00cc01891e3232618c40918212a8f3119c0798355026603fc88880fd21ae4d148a680270202040ca2394791f9e03640a0801b004a4d64409812b025a14e4b8e844927b2127c95394b901ba40c2a23c45308ae47b4a2391e4a8f3061401680d902825b52a23cef11dea116c22f91e329ce47a29a2c1330206040400d80271de23bd40ad934523ce511cb6e84bb1f9e51e422d845f08ae47b48f191e923ca539e292953d0e9151e607f911101be40c4063947923ca1294ab3547981fe444407e90d7005a00fc1aa80f3004e51e48f481450fb64d6440994b9025a127c29c8448a8f303fc888813523d6129cab35447a88e47a423991eca88f511c8f2846723d9511e099934523ce511c8f1846d23d9511e07e90d7028a114c0799507080200cc07e90d70a8e051401f835501e61f6c30f91eb09465a94a9796faa68b04cc0ad801b002a03b403c847123d9) (q (ReplayFast.packedGroup 6 0x1ad49de96b50931524e3a786a52b3a583c173894129260ac2b9dc267063a087c1b782cd10ae21baacfc72b2b3d507e138941eae731fec46f8627050e1bcab9bc27925595cd605e84caae671aac3a98626ae63110c264572f8d86126ab96c20103e149ce27e9272ae571adcb94c27305615c9eac6960e90ab087c42a93acac9f1e54b27572384b619baacec6c90d4a5674b0753cd84c24f32b90c6df04de0bfc35b82dd06c20ac2b8ec46708915c6e3ab970a90930ba41308849052156a6ad486f2ab071ab43ab970b2b065232472c6a511ca4eb2b8bc3e32e2b5c2c42cd4b12c1d213e1e0826105d249749e6884f126d140e42c92d48a03140428157118d4e1d543b3960f128224fc49e87fb11ba1f74313878506661e82b87d575264a521ab86c31b076650c2b85c3792dab1db43c256d38c225b4a007c03f001d499e2eb9266a8d71e6ca3553df8f364f7a9f3c75f27cd24ee3a3893aad771a9cb5d54e584b25392b4ec2452d395a2e0a3968aad9b1154b6656678d0e599a002c04300095a360a3968caa970524aa54f178eea3c5aadcc7732b71549e22f9526a6ab03e49aa45cb8102172a165c767059558362f296ecac175834b05559b8ec2566aa99c25b2a6554ae239952aaad31ddcab4471d8cee1c72428c6cd10a124860178920ad870c74b6a56c18dc25b02ae8c6c92ba157f622c95fca99b0524a6652a1808e4a82b51c1492d45539e06794e6ad43034cb5056bd819e5af2b52c0cf2d855a4e0a296a4ace308f4b38568781c25a1aa9bc1472a6d537e06494de83c718540f1552d8ef654b2b21c1592d2554ee12a9642a7b3119ca9d4ef388ce4f621e7c3cf1de553e612a94f8adc7058cb7142c788fe0b1aa63c123298d5b2e12996caa9eb0954a7a570584b65c7ab80c24f2e3952be11e94ae883711f420d56fb8d4a500ab3cc6872cf1246e368891aa9d3118ca7454ad84a252b2a5dc0cf297541fe06d907e922f1dbc48b490f827e243a485c76f121523f63ca88fc91df00dc47756f5819a0bd4b24d64910b52a8e1c88aa2ad6b021cb5a42d181c20b42b2cc0dd2cb150ce3b09432a81f1184a0753d588c64f5295cc1e52571191e2308646a54700e495156e18dd6030c17255b987be56e449c56d584c60f7c1cc56c18ef657a29a3c325268d5aee42c95d0a8fb0bfca3e44258cc21092b5bc26f05b95aa6338867529a55a9e3ae83d524a954b62ec952cad37337468e83dd18694cee12b933aad2f094410756938ac204eab42c45f01b61f6ab3ac6bf24a9590e2369726ac57148c2958748abfb15042518434801f003c0028003103204baae0c07700ea08c4acac0250275559e01f81450fd1519610794650421559607080c505a24f8aaacc5d70ae5551e13d82d927c554ee326844aaa4f179c25384e0aa0f05443f455038d6e1c4aa7fc0e70a8553de92684e0a9df1a5434f84d283ef53bc0fb54e58e1e12b433754cd866e0472a52d40b0cc951e63428695056120b641d882c90c32184415547181c60312938c25924e1511e04b80950d4150a607782590e1e0c529ecc6450966112a9a3c32300554d160f294f6a6871b7423d86b50d414a860aa9346a4bf0c741b99343073147963cd9428a3c7186c30c87430e6e15c48dbc463089545ee06595fca1af14bc296876325210b8e038952685b70b8c34a82da9deb1ae4ae04ef3a55a1d7434692549de325143da414b8296124a44bc3bb15d918ae18293328c430ed41cd461f87f61c4a2c3c0e50a87022493e44038d6a0964387931909250d56353957485971d34ad242c7815209d404c422784ce24620a5c6c324fa1252099c4331171042607a9674820f04fca804103ab8a049a05cc13300ee01cc08485390b0e02e422c810723c902e6084814b0206435c07e908d06aa03cc05c91e5008615048f5925f2cda4a84b85914c8173052c08190d701fa42341aa80f30172089c818803d24be59b2113c0b90266052c08190d701fa42341aa80f3044e59b402094e5236d089e08190d701fa42340829111030606c48a640b98206435c44b8027026601dc08485390892040c86b862b23d614ec2a184b5206247b4013810321ae04148888081009a04cc03b81090a72113431d8449093e052c07e908d005e0d540798ef31dde3bc477a824f04aa096c32491b72326475cab081e1066e1d2c08c8227100e20348f19359107e1f4441c80b9044a100cb4a82cb058e0d94310956e8213052c08190d701fa4234017813306aa03cc013861f23ca041c8f6824f04aa096c8bd91b72326475c8f48041066e04644068811262a22d431585850bc247aa083d1ed004e040c86b8109020e511c8f38053029603f48468105222204cc079825504b6464c8eb833722f647a408c880d0fee5c4c22e8fcf091a478a8bdc10321ae04cc039807728e1187e08190d7026601cc03b8ef11dea187c22c845523d2478c292970d0ac2558230fc10321ae03f484681052222063c08190d701fa4234099861f236e09348eb82492326010c0a5802f020a44441aa96a3100e203444e931522f647ac9ec84350802478c1139344a7b312a49a2517b8206435c07e908d005e0d54021814b0266187c8db8249232609348eb810522225a8c406917b2629187e30f9345a062040c86b81bd027206c408190d7020a444407e908d229a060c8f5859b1619) (ReplayFast.packedGroup 6 0x614c0b4816f156a61760ef9740b0a71c745b783b118fa612cc26985b0eda0c741ef839b110661644a2960f265a4bcc2d998530a2a1624ab88c8707a62f02c2dcc7507a62eb2c26c3b12d86220c4a2932d0b66098cadc86cf0d92612c63e871d309a170cc2985150b1255c43e68dcab0a71f346bc584d87620a0c63e871d0f9a6132c25c3b10eda31f45b7871d30ba0ec41ef985b0daa4b54a21c93d10f6510cc259852b0bb0ec463e871d04c656e436486d50f9a3552c2dcc5b07a62e5a17fc26f0dbe0bfc16e58599106251444088d10a12170c3db98578cf21692c25c3b12d860f4cc258a9ab0ab15d43bf86468cef220c4a2887d0a12170c33b9360b0a731d40b78accac5314542c485730aea1cac3bf86470a6531f63b6874d30592dbe3a898528e3b0ec41eb83d50e3a1d445b7471d87aa0f5c1d883df063a1db439488dd10ce1c74283875b30aa2dbe1ef831d0f961f245b782632d8656e444186c9128a31f463885b926592dbe5b48a8516de05bcb14960eb0ab0de419e95b5ab6a1e1ac29c3b10eda0f7c18e872911ba5c2ac28c4470af5613eb0792d50daa3552c26cbad1b4261161319844b0970f7ca2196c302de2eb2c24d60f16462c14c23c6d50b8a1edac1ec6d50b8e1edac17c6d7307960b618e83df2d521e84c16982eb08b1b24adc584380de01b41c4584184c61b2417495b9307f0ee455a42a38efe10fc2b84295852a0a8c350583d8daa300ac1dd40f0ca9542630895092759197632e877f0db610fc3285839975a606459354d9ae4e1bcc1ba82e7274a5364ac9583787be6064b868acc844f1b5c1135835a0e2068484f54678b9a519a18fc615063e1fb2bccc7830de215f4bcc57dfa7ba4b8cbef802ab0671aec971983300554fce13993f2b02301b4c085833883e124ac18c6d70d5e140aa4bc379292d60beb548502b05b24b433d926d1271214610f8850b0571ea43e756bb8d925aeaa55c6b5007600d4bda94aab0531a14c1452c38dd24b0ac14d51f093611a4282582780da0c52c12c3cd27d21cccb3a5823808e01140df582187c65f12c0fc2fb2ffd60761bc975eafd35fa4b07581b87aa3bd2c0cc3b92d851d763ae83d52ce9605e13195b8b02b087c43e886d06dd604e49f87b6b02304dc0ed97bcb01f1db496588dd2f0e0d9c3c2580d8f923432c05c5d70186602a0eac06f01764fba0e9c1d3009e07522a8c6d10aa1602e223847b24dd6026bbf83672f0d601e47e93532759601616d824f27dd600e1e08502b00349dc16e57ff84de564a33bc6770f6d56c6ad896faaffb093c11b57fb843e5e1abfcc767261d5fde934853eafeb1b2429f57f3a88e0602392c3b904c61aa439248ed83ea52344768340afe30c6c3b394d387c21b5c13394d2a58f0ba4ace43318c4e0cc43c245998f2255bc9b08599258d5fbe06186eb26121a7c17057ed873e5fae93688e6afd324f443d970caf2711dcbc957e78186071abf2c69505695f8e36b82caafc31ac431957dfae9e5f7620f840eafb71adc15a57d98d9e190a9d4c3bb04c61abc9d4544b8636512caba57d78d4a23aab43c24b2d0d5f56397861725460d62be9c77d0e915f461a38748af9f00e401b835e8c4b04a431257cd81860b6abe5c8dd2efd5f2613993428e3b1e4438e57c781864ef2be2c6d725a95e76276979d2f6d5f0e1248232af831b2435385028e5321f4be0471d8e3a1ca49b088832f8324fcad5471d8cfe1c72bdfc0af059d5ef60e381c3011e0312bddc6df2615028603e80c901415cf6276973caf731df42ec92f8a95701ac01d803500ca5a44a5557b78d6a13b4bb357b589da11ec24b57b384325e1a8fac5f123e95ec62ed96aaa73f511c9cf57af83463e7abd6d74f2bd14bfe3b692feaf571b843284a598fa604fc52c57a98efa1ba4bd257a78bb6438abd2c5d90f7d5e8e01d80390c715e863be8570af3f017401554818c225202bced6b509995e6e275860a8e4b1c941cf57538ba25d4abccc4d50c155e5e35d8496af2b1bac267575389d65d4abc9c6d911d55e46251863c908b21144154ca78d96329abc7c0490096195abc6c69f05655e2e110884510315e2636386f2905b20b40fd57878d8e1da431f5785a7225e0e9ad81d0af0303dc08a577f8ed21e123b0c6cb0de510963b08424aefb1da431e577b8052107cb9f577981120602bbbc0d926a94e7e15c81808e431aa40fa958b0c4e1c849cf57758d4a1bc2ac7d6fb2b1e1bc2990c8f52641595e35296572e355cb6191972caee71b843bd8652aa871fa4aa1572d84e25cb2bb8c68b0d3e0adabaec47b2eb95dbe13b822f03e15db601c8035055d5dae235860aaed313acbb3c47b09311c9639288eaaecb1a2c389548b8eda522a9c9c77f27255d8eb5a81c4aec311dc2d2575f843e4ff2baec4eb099d42ae3b090aa8923122424886a0ab171a94ac5575b8eda2b92bacc6a52df65d5eac786f2aeab1fb4473575388f64c22ba8c68524c31a4c24950ab8d7618cc93086349f1f42ac0cd819f1f1d5d3e025844500555d360748542ab5b56b43c2574b915e240aba4c09701121262ba3c047008a071aba2c5c11af55d0eaf3866d0c654ff63b486c70c7e4ff43c248bb892a126401d92e28aa31de430884332da620c41b688bb0aa15d062e880c3038949861029260ae7f18e4af3820ea6131bac984573d88f6))) (q (ReplayFast.packedGroup 6 0x1e5418e860f0e9a1db4c10893f26c203ec355894130e2021420388dd014605dc41192b70a252186abe8b1f0d860c341ef826f056207cc31388e7248a4b5499692f30daa16f45908afd30162c323ecc5a7014519de2d38b228b33028c2d38c7d077a0edc5604523880a2b12286c861039d10163af8429282a14b21c9c16507f909b636e946c84d7028c2d38c7d076e0ef4560957d0eda31f41de80a307be169c58f960f127e2374b2585ed30c1028ec3787a90cee1bbc05187ce823705149bf40a387be19dcb07893d0fba1b24c37876d063a0e2c135840504da1d34b5d86a72aea0ef4286817302e20e4c2ce859b0b32244cabe86150c26183c141897712f225ec4be87d300261f643ea87d103be209c44d883b0fea201c0e9841703fa028c08d8eb11d4e3a3c6f48e2b0bf2081c0558523128d244e30a86130c1e25444aa96b90fa6004c0ef8429104e226c0e984171d4d1436136874d0cee0f7cb5d83bd063a1db413586a72c1e24f43ee9575080a21ec4a087fb127e61bc38e8795044e0e8412f867f26c2141c284850d0ec6244cabe8979155a25f458882fb0d86162415882b5040e02ac4a3450d8a12141c1c5895112aa2afc4b685892b965ae2136c40504d619dcc37850d131a2624a3f8acd04da25b61ef960f127e23744a087fb0eda0c743ca860f0e9e5674b93964b2df661849b080db06fa0dec22e85090fd51886c2f893e8a1b0f7cb07893d10f625043fd893f30de1c743b6831d0f2a05bc31082270742097c340850d0ec6244c361957d2cd230ac53582fb05620ad41038201015202ac97d89470b224b9a4a3c7630a5a14c421194428a1b583c49e92e517ae14342d285070a12319c36185892926572c642450d8b8a614c62d440587be19dcb07893d0fba24fc46e894111be1fec364876d063a1e54202874d2d7661d43539575077a251c4a58a850ec6244c54986bb085212b410286f10f0613542be8493298e4b8a202c26b07be19dcb0789410d9261bc3ca84051536098c354986912322cec0b9817103be1434475847726e22c22286d86f131226341ef86130c2a2cda202c3df2c1e24f443d92e51282237c3fd893f30de1db418e879502de606431083a116e619d43408763136626c4364891317761aec21484ad2b4208145cb86f10b8a13542d284930a0e4b8c091853484d70f7c33b960f127a1f744a088df0ff624fc364871d0eda0c743ca826b0e9a5aec3539575077a1014560896f12da1d8c4898b1f28661084a6c44058e9a0f7cb5d83bd30ea2a3a135d86f04d62c9a136d57d167509aea44867726be1d8c1ef960f127e25043fd986f0e3a1db418e879504d609b460d981f1226364a136c19529a509aea44867726be0f7cb07893d10f624fc46e89410ff661bc38e876d063a1e5411383a10cfe09b41358a4d1496306cc0f8d930e9e5674b93964b2df661849b080db06fa0dec202845d0fd65a1428687d0a91319dcc378b2707be583c49e887b30de60645d6535fa6be51fe3a883df2e294d7ec378c748c4305bc31050ff8d86524a751d4d3032a089a59bc7d1104a074c75146778cee31f41de90ff165e43fc33b8c7d077a61d43a6871d07be1db44c18981152e51fc59b8ab104de0bec36182b1056a080405492fb0ec6077cba9984907fa24fc1ba834f11ba61ea59bcb232afa2cdc30786ab26bd4f0635a84f908461c4c239852ea1ff19dc87f87cd0eda0f7c3a68c7d076e0ef4c3a871d15222b0c18686b72afa2cac30786ab26be2aac13782b103e6614c57f984712821fec313535f863a1e54c108227128261f449f5287a912169287fc6770f9a31f41de8b1c8cef61bc33b8db530de36845a4816f044e30d438e83df0eda0c740ef935f178a0bec137985307fa613c49e887b0736069c0d086c330c660d487f928705614d7e0b783df04c6606448c98590d9e1b546bc8dcb28ce355233bd86f30ee1f34599986f0e3a1db418e816f044e309418286771b561ac4c408bb52ffe09bc9e08c7f05624cb41bc8751076a4d7ac40c16f044e30941ef826330322464c2c98808cef61bc0b78227184a0c1438e83df0eda0c743a78677176a1adc13782b103e64f049968941127a1fec43d83a10cea189a9e0d853278119de0b78227184a0f7c18e879504c6606448c867731031b3c36a8d6b1b62602c6a4587f8eda0c743ca94d33042089c1dc8941127e2cec307874f0d5a61f69b085a330e161ee9808786b0f30ae41955877b0de1f346c55875877631f2489c8dd122561a63a783df2c1e24f443d89410d921aa4c3458738d26126ac38c7950dae099c47549138c1e1d3c4899866b0df1c74929586d8d82199ac35c79504c61aa4475542da85a0ff2c34d7392d85619eb7d9861082261962be852cb0c706a40d08fb0b0c31d3c3c1585b8e9e5ce2c25c46b0a69510e0928078a787104429a535f83e64d7a5b7c26f05611c761d8984b18fa1c741ef93c316de616c2dc94432659617e46e970ab0a7030c17d86eb28f55c2e3a8970aa7870ec4c258c7d0eda0c74a69871d04c65b0cadc88830d9e1b544a2932d0b7a16e49e18d671836602c6cd584db0162c62c25c71d07621db45b78c7d309631fc1d8831d29a630941e98bb504c65b0cadc88830d9e1b544a28db11a924cb46c585c3301635aac25d84b076231f45b7876d063a534c38e984d30b6) (q (ReplayFast.packedGroup 6 0x18643bf84470dc610943a486572ac2581a241c4830182134abebc60f2fad4ba630786ab25d24e9a3f1c7e3073d631639185a4b187186430b866a999b1b2466654d1869614d2666d5b919991ec63d898c30e365342c61d2d50e2a1ec2c60c6a70f4156ae3b995aaa737195c329840b2e390b361ee8913043e4e6c166532784de4c9ac5fc25b071162f63b19345046209341ac58bb84aa0842af4c123021d5536aa683a907561ccc39d83290d1a1a5413f973f2bd2102401558b9864e09f42bc58b7ad8a02b2c5ac47d28d962a63e198a8b167108429a58b183360cf2c57c1f51d85615e92288c90a12170cc2b853ea58b1b4496258ad8d925692c55cd892b8662a2993c6e9264d62a65988db8b14f02240154b318b562cc2c52c1f302220d02c51c1c3011e071ac50c763007200dc1ae563989de58e2ae7c76306425f3cae7536f9a524dbac4fc5eb244d627699285a282671b44099589b8b6a16ec65158998b6a16ec6a04a6b88f629aac4bd325274d62563b584330da256ba95bc76b256d61ae307986aa8fb1adca3e58938c4e0a14379589183ce0a02c47c69f0925163e2e787310e56163c09b8574b11b0fdc1ab588b8f9a2d2a42cc76710b1622695f9308b10f328c0518ce690b32164c304ca1aea63282c42d24525ed620e10f91ceb1031b74264587f87c25672c3ec0db01aa0a42c3dcd0530ef028c661587599d6028c65458719a3a61be0518cdcb0d71ab492b58698882132243ac14d03b221d41c0586587722e02c28c0a315c5613ea268390a9631d9cbfc94b130c161363b88b16b093098c474582d877660b2c20cbe307be2fd2c1ec26111f5530655992f715c11ece3da87b30cf65302c1cc2e705c160de3b987b6b05f0f8c660582187be335ac0fd2f71969606630783bb30d624d49d358158d921ed2bffc5ad15e95f662d48b4caf235e4437857d58ee660b2bddc4410af55ed6a0d86950f7d5eae1e483a8a8db1ad4a3657a38dbe0c14389579b8daa17143d7558d8ece5634bfc577b8d961b3460257758dce1322b8ac30d2fb55be69d582470f095b2e3af8429092a579c939568588e25be268dc5bd1a171dc49874cff8ece1eba578ccff1a162bc43e58d1a99ff5a1467f46358ebe18d2a75c6c129d52bc65788cfead770ec49294af18b562bc2b42c5a915e1592e01080250301548e40b88432a45572e03e80b0ab7f0a94a7f55b588d600ec02280e126750f461e8986cab33056c94855519f5a0694836552788f613b424954db8bce47faa6cc6ff2d89531e0738494a9871ad4a4d8745265e51b2a55c4ad08525662a49c1110a69523646f887ea5674acc08e548981ea59b2a3fc7452fa951b63cd97baa8871aecbbd5415819e549a9fbc3d3303d4f263b8983ca7734af4a55537f8ede5f629afc6b52f694cb6356948ca5cf07a4b655289a51201e402284caa50f0104aa851378e9e4fda5b7c2fb16dd3a9e32c934c9d47303c618843318053a3ebde80e1038d38ae9dc9075034a3eda6f4c91326a65fea63ec31d302a244a59bc77b2f552c4646688d326c2220c33f839e94d713b42644a4d87662f32525c6190db61c4cb62830d2be51ae635c97a29367030c937497db0c2569c4bdc6cb09b21bc24bbc3dd17b1244e18e91368fb31734bcd47298c1e530cc30471d81ea536a2d1c2670731153e36584d92ee910963bf9850867f36d42dc8da084d709c411841d590f64b9494340fb8ebe5812051c3df0eda61bc05180fb03aa4cb4979826b0b724f142de8d9b3016359a0eac33f01f6028cc3783df0eda0c743ca8941127e24f443d98390b522a6c13183a103aa244cc3f860f0e9e1ab455a93610a12168c47586cf0daa1f620eac76d30de028c07d893d067e21ecc1c85a90b7224fc46e88b7128223d42ef87a9269a10940ea8b190afe153c3c5836b122e2d0c32c87ce884b61bc49e887b067e03ec05198390b522a6c9a6894111be23d439486d7275a2d0c32c88610d52610437941d5b0de24f443d833f01f6028cc1c876d0b522a6c9a69837095a082c214898f131624fc46e85df0e3a1ea44bb878b06ea1f3c38686fb084a19641fe81d503b601e24bbc5150ec661924b6c8dd0809188636e84cc8a27136437a44078d921bc219fc31d0eda61bc05180fb080e1ca411394d3032a0c743b6986f014603ec19f8913080e09ac49f87290f2a1d3c3079361044e1674593440781f6028cc378407063a1db41ef986f014603ec19f89130e9e183c17d826f0e3a1e5449f862111ba144c9b085070d86524c430826f0dbe4f4436182b1040e0ad4055976d282a251a489cd930b522cea430cda10b522d22411c5df0f9d1f665a1984d16111ca655a85998b52306a19fc33f0b32188407d986f0eda55f418e8bd71d462b322ccc0fb014661bc1ef876d2c1e4b549969821186a60bc9e485bd0cb25244607433f81f6028cc37871d303e0cfc289cc750b522b3219fc6bd0e3a09bc17d82b103e603ec051986f07be1db418e8379067e614c289433f8ea2219c46e833b0f0e0ed42bf8b190ebe0cfa289c93f0e524b541da86d516110cfe28a833e880f4cb4c2993c4867f219c46e95b5067d09ae99698210b72306a07dcc7d30ea0ef407d87d9151d03ee2cc826b18fa0ef43a680a30e3a1db4abe86770fb22c7c355886101f505deadf849281f731f41de8aa9044e) (ReplayFast.packedGroup 6 0xbec5c198ff07e664741ac99090c83185c66a99070e8a1cbc1ac93988c7f58c430c8cdb1402281430b8cd5320e18745e18ce50ea618fc67187691e3a3c14c4b8219047249dc15d8e5b07620fd49d38eb7126a24cc0a680d711ea2374b7c864108b21e0a31fcbc319ca186466d98970c7e1da46715897ac623c144e9868f0d320b7477482bf17cd18fe30c8cdb0d8e185c66a821924ee18fc72d88f1076263f25e1d631320e1a3c34c86192cba1f245c18cdf1e0a0ba45f382dd24ee3b3c5e198f0ac63185c30c963119ca1f243325631ac625ece30b86190f9a1992b3ed67d1d49274e30b89d3312e339430c8f4f0cca1f34b18d63119a1396e30b8cd5320e1a643a286870e5e396a9ccd399189158c62d68ae49cb70ac41ac8b8331ce31225e1c61719aa59741ea8b8303ea31224e9c9d307e62f0a53ac6190c3a092c11a4a6f94ea01245374e3bac623a72537c68f0d3229bc53ac74514e9323601b861d0c36023c07f802a97872f0c3478699315e0b725e1cbc3156e2f0c6468c3d0b563072646c9d307aa3232648cc2d03ea2d82646cc8d320e3c32646cbc31c762f64b2e8b7513a60ec41e68c53063a098c1cc887f11ea1864644868f0d320fcc3e482dd191a5ecc6484e3b8c3a597430b8215320e38ecb018e5b06d63b64c57cf4f1e43186430e824f0469274e79089d317861d14c4b98af27d2647ec8c8c9318a60ef45675919b2320f0c1da8d24b2332d441db8af8b15f30f45ec83c3156d4dee3a28a4d27d22d841c883bf17b129369bd8d25149a324a4e9cbc3320e1d14397835913a6599eb3398af32322d841e292531879646639799070e8a0d64c7f861924ee6462c57c745315e2be49f48ab6b2331a3c34c82dcb15f599cc5786870e5e49545a858af87762a72b33c6190e5e641c3a2835924ee07cc1ad98a10d1e1a64343861d0c3659741038c33056a599c1d6975705be021c091802aaeaf30f45fc83bd156d30ceb2e86170c320b9c17d830d185a30f461b86ab18665d5a4e9c61924ee1a3c34c86170c3a018402289d304220bec16f5631ac623a4ababd7572e655fae0fa8ebc8b4316849744bc38c32187415d823932322f0a6e0d61500ba150a5e1d7eb0c322bc430c86171b821a643a2861d283652146448bc3042a62bac8ec6990e8a0fcc1d3591b8b563672c4bc6190c2e1f243328f4eafd7641c3a286170c321cbcc8d98972cba1f245e197eb1b9a19941ea835905d263fc782591b8c32187415d82393233087c76c5897863a186430b8dc11ba26464c4b85a2afd7185c30c8dc117865fac64459198c320ef45a2591787ba6436578821f17f1641e3a283ef0d320e9c34783f72bf60b741fc99070c323ba479e8f051d6e3d3c50382bf17f22f9c4e8838f06da3a2c734810525be0224c868ab6b22b640c54e5913ac0639a2c88c49f0c8d52dea5b8f6ab21f11647b555fb8c321874afd4a75b216526a503ca0714ea087c4e9590d833a381ac85c17d02fe4b7a4bbc97718a564266728c49076e327ab28c6170c3211c4b28590784b651ccc7d98e8b20b640c5e68a9d077a2e42c81d9031a4a0f1457c590387760ee45a857eba65a5facb8658e3b1c62b3ac80c259318563fe30b861d31a963f63ee93a6a6f74dec1e083bb18a563ee30b861904b611b433558f99bd63a5c1448e90af3f187430d80652f3d63de1278232b1eb39bc73982891bc963c63438699056263c478258f39dda3af41448df69c773b0c78683371c7563c6397874506b23c747678f3d06660a1c5ba58ef88de1d14397835b02be00e434c8687056a081c0748078b1db17c47a958eb8c32186c2af844cb1d31a5c3438492b1cf0f049cc58e5ad6a0b82c71ca9d03ea2cf2c70c3372a95637e3ba863e98671b343638c32b1bb1b1c3658d52b1b70c6c1db833ab1b3093c97658d78c2e1864038806f0cd163561288210aa6f001ca9b567b820a59ea9ffc7690e9e4ffc31f564dac9a3ba2c67c46f0a0951ce23898c2a6ff1d8cbe79472a67b03440a38197039d33fe2e78572943711bc99e4a13a6464b849bf4a0f93160efc4f74a0b87820f144a94a098a2a4bf2099c13319fe1f2c509413399fe284c2c480450096633c67f8a1331aa282450f857d1416283c2e081331435635627584ca99ff33fc50758d38dce11ec26958cf941e17e467f8a12a63b1b74025804508f64c7267fc5a912c9288636a8cfe82671424c678a2131a204cc57858d18dc21decbc758cf8e9a1dac36a95bd0a7d6336232846f099126ce9848ccd1365632e1e198c0b07b1abcc1e56e780725b9ac64c46529e6157c0138448a723011c025857aa71f4e3c9c858c785f60acaad0c6c32b4162ae2f3916e88f311e42d25785832e01f4bc258a98bae070a112c36b044953c602594f0af57037c6e9d84307f9367e19097aa968f367c6e985a9168d61664a097958ff64cb2bb0c61d04723b92166c6d30599374e6e98b30ac0f0eec13183e1258b1b5c3d84dd39ba64b145a352f38d5e600a962c5ab1b3d374e3e58dd29b770f04ad241d58b861424c2c81d5074224f433d87b69b731424bb04db388f65e526c4c3dd1875343e97992e1122d3336231844c98fb1dd49624b31966236225d9c77718f92cc6c548dbb166236e4c558d0f2c0e0ec41eb8bb304c6631c6668db2b18f2cc43e48db8ac0f2cc49298db8aac3))))) (q (q (q (ReplayFast.packedGroup 6 0x2d40398be7b1863ada05ac1af2d8e3a740a88459005a4a441a98e91048a1fa43fa96a11d2e539475b400f891a149c057849f09da2f9c25881af1d5e37ac754802d00fa03240d48ea1001e584c75b400fad8e3a740a88459007a186430e929103720d4c7258e910a8e09143f4800f0ffe0dac05a8e93057608e25f3c5270e6e1a3c34b87430c323acc26981ab0aea4922513c5b301fe362439b868f0d2e1d0c5f396150112012c9c8848d0302132496d92f91446289c2e182bc97cf16cc6c485270c2e1a1c30c933f09aa2f9cbb484fb0c8e478c3048eaf1d5212a42a08d2b1a5a34bc35286c72b1e34c25f3c4690b66149c30c94630c8e478c5f384a91d523d5c07685e10a0a4dcc3e282bca8c716cc29380af00761cdc34786970e861a64343861909a6012c924857502a6580c0d58eaf1bd617840d48ea106a63adc9388f211d2e0accc7c82df1d260b045ad4be78b6603fc8f193990bc22f9caf58eaea73316cc39b868f26e64dee3df82bc97cf1a1c2d685a917cd4cfe34b868709314b6e25384a91ea53d4630198e89e3b1cdc3a18047009615da784c04528c53b6e16196f49da3057c75ec46f0b29396e3a1872f0a59362630b86191cb6362275dc0fd25bd396e7a886970d0e1c2c2494ddb9662169cbec4d898cca3d4266ac38f06da2b42666c1bd0aed32463858664991b1a1c3978c8987ea495262ec7c9164d30ce6af8b0d0b5a359a5f3d6a71a812f6634b868709352f0e2f2819f02820742539c0451919298630c861b1999281e30e861b006a629a500c24b05a64bb204ec07f01a602724e9c91f0f0524ae4138809299923963a1872f0a69217612d94728c83021c056463f84820dac110450d81ae1434178437d8196035c70942c59ca203f471942bd8c3218741be88e50c7e0af442e82351e4201a4537892a857b0df415d82bd058a19041d8937a8c7f23941be82bd058a18fc4e999070d1e1a643a2821906da0d9c1728be71ca606dc2bc48e586fa0af416286410c7e274cc83868f0d320e2c52688e504320d9c16e83f31e1123961628641057a0e2cc8389d30c7e293442e8a750d1e0df434c82e107b60ff478481b106d2395a42ec37d0d1e1a645e182dc86fb18741628617057a085431f89d30c3208e442e8ebb06fa0e2c1ee8c9112ed217630e82c50c2e0af410a863f13a6641c1b38ebd10ba1864503863f13a61a643a29917043e15e4539990a86fb186430e8239058a185c15e82150c7e274cc8386990e8a3b4c75d83691c9e011c1be85792c06642c718833713e50df64bb8a0103ea2e4215ec2c50c7e274cc8387450c321874a42837d047225dc5308bf9321a3b4c1b48e4f057a239475d833317870fcc76b4a6193a618fc1be83dd058a1d14a4289770c8230f41db861714024e9c49988dd2e1630ea500cd1907ba30b21bec9d3058a18fcc83868f0d321a1c30c861d0c360df42d082fb30a651ec16e82b3017e08d47908035005601dc2258cd5058a18fc4e999070c32322462e8f1d1eb60da42198e69027231a2495c9d3058a0df431f990719aa314a42ecc9117b116863478699008a0124172437d8d1e1a6430c9277299e0b72162c6190c3a217411c99070c8218fc4e986990c2e506c1be8a0106d20d9c72788e5057a30b461e82c510ba186430e82390d32274ca0d863f14020d9c1b48e4f06fa011c47282bd2cce3b5a162c7450e5e0d4c49542bd9da2376c320863f13a6641c30b83dd057a0b141618d251a3238440db81bd036239c477283fd1a0e0ec42d048e583e6190431f89d30c2e1864c7f830d18660f746928af11a32347c3a988e49403217430c89d30c7e187411c9907140a186442e861d0472641c769869913a6506c31f991706fa190430b98bb07a65d5c784437d8c32217430e8239320e0df47698a070e8a6284397835d13a618fc1b68e5301fa4b7c03d83590d32506c1e9991716c22f0c500823d0c2e199437783f31dda63ccb7a96b51c290df6c8389d30c7e2f0c50080310e5e1d141ac83d306ba1a64a0d86190c3a217411c98a10d1e1a5c30b836906ce0914727804701fa054c09d92df0cca1bbc6c48a6106fa3b8c239852729e616242ad990131863b6c76e8ee509063b440378e5b1dbe5a44b5a96cd019a384272dc04308aa036c99f4a618c32185c332863f13a60d9c0a8966f07ea1f343858ed11d263b7c2f9845f14c2587a6c4cd891a452f0ec8389d30c32187442e8239140a18fa42ec63f13a6641c34786990e8a186430e872f05762f0c9e882dd05c208d493b8f2104760d641ae83d3191a5ad41fa8f0514023a2c7038eb700fe0a240c2885c9787641c17d83f31785336e37992db3181335678e962f06d2644a5f3cb910c2e3464c83861d042a5fac6294bc38d1e1a643a2872f28fe0d64c7f82dc8c83597431f89d3320e185c30c86410f920f54332947f140b3c741b38ee894033af476783671e423aea320c61d2cba185c10a863f13a6641c30c87c90cca3b3c78e83671dd208d453a806931e20fd4b1398e28c7f641c3a2872f0c7e2804b2e8b8331fe0fccc8e83590c82327c1d98c489403339431f83f3323a327c5008cdf061a2e0cc7f83bb0c81280631f991d07e6186466d8a0117ce1b4c30b8cd519ca1aac17399070e8a1cbc3798907120a23643ee9733274e07cc1ac9908940318fcc8387450e5e) (q (ReplayFast.packedGroup 6 0x191c02580af0d1e1a5c3a1872f1d56133c4ab8eaf08be4cfc29896150bda351473540b39b1202cc246870f29be37f2387c6170c32191c276848d29be199470340b3815e362405986970d1e02bc2668d890e1e23fc0898d8908da185c30c866912d21a5caed931891ff02bc347869904b2093c77c8edd05be0b04552470f815e3d6c059c68f0d2e1864059400f800a3624007870f11fe3d94a6f848d1c0d322609f9488940f211c40149678b36152ca6a48ff885611b44b380c9019a23fc24684e31be5259e236842b12ce1fd43ff880111fe12342718df3016e0aec16098d91be123fe23680af0d1e1a5c47f496788da10ac01e80af0d1e1a5ca6f896711ff13346ff811312d212ec12c824f11fe3bec1608ede92cf1234385880b0c2e11b430c866927ea08ec12a8df71bde00c4a6688371bc2149c70048ff88da1a3c34b8699099a37fc4b48113154a351c25d44e38c2e1864271483788b2541a387ceab0bf71234a6f8dea89c71c3c98f400f8856115c0028d89001e138c34b84d50d0e12646c4869708561a3c05784d5099a115c067803d0bf62bf441b86870e5e169c6448b08906f044c4b48423097608ec4b384e1115a1fa441b8e29029239d4c7d8e8a906f149c74280e50076108c27084bb115a08ec41b87e92ace05447238e752c06591c47f9293065a0d347378e731ce239ec14394ae8bf71a5c215868f015e13344b487430e5e161cb0a965d161214c457e85a70c0e2bfa271c6970d1e02bc26a84cd019e00f430b86191cd617ec6968e4b12d258545038e2d01e604fc6e0846b020e59b4406823b11463adc27186ef0cd117ee26a933e801f1a5c215868f015e1354266800f0bf637ee2d38afc8bf71a5c215868f015e13542668afd0f26167c34b842b0d1e02bc26a84cd0d0e2c2424c84230bf61f2458245fb8c2e2c04584965d15161ab404d86870e5e49541d8861916061a3c34c860d0dde1b1c4248aa50bf619a498f8d47849e0b7a2fdc6870e5e2c2492a83f51d6d003e22b80cf1e9500166c48005001e39ac2fd848d1d56033c0c78e2d0a4e3abc2f6845f1a8a3aa42528f4a9a8b033c30c8647093e3b2a2fdce6b032637aa007c005001e0fd42fd8de5035239ea2fdc195032637ea089c03b0e8601cc02f806d02c6044a097c5a91865003e0578d890d1e1a5c30c848d001e02ce32392490bae133a007cd89000a003c24680b31ea639fc067818f1c7a149c7ab845f1e5102ce00280b31b121a5c246868f015e133400786870e5e04bc2fd8c890a6f33a469b85ab1a9104be3a18697091a1a3c05784cd001e1cdc34c87451d46033c22b81b30af215dc09785df09c222b4455881726b2539cb5e8e851c8e001cb49412f825e1772089c947022504be34786990c320fec3e187c505c204bc29b8ce98b5a16a46a0453799d235246a28bfd194a351c1de8de8825f35642d58d3e82271d0c39784230a62056cb6e812681673624246800f1e6e044c29380b30e861cdc2b886970d1e02bc26685371ea63d5c097924d282914de29b8f5d0a82166c6934537819e539c40288b30bc65b62059ce851cfe3a040679419282a002c05988aa8227362479b848d001e039401e936d1cfe3a0471480cf0bc6115c0d384e11cf622b445588b3106e4d64b5e802f00f6002493e80ad05060a9c7398e6f048614dc089805aa6db063c71f8e3d019e178c22b8f4ba9ee539a79bce871e6e063c7204f379d0e3d642468f6108ae033c00785271ece3ca62f68ecba9ee04be06794b8801f1234007812e9d471234097ce81032a0fd4796400f8c32127c32384a51cfe06541fa8f28800b02bc6c4868f0d2e1864007812f000a4dcc24684cf0c8e3b2c39b93731a5a1d0c30c8d890d1e1a5c057848d099e191c2bd85872cba4df4751936d26f53a8e39b8d2d0e8615ec2c3965d1c823d640d38f372b7e3c04057868f0d3218647a582e105863a8c2d58bfaa6db1ea430c8d890c8e28ac303936ca6fb1a3c34b80af099e349c2d58d32a6e74dcc6f081a907ea38e29b9c1a5034e0fd46fd536d857a1cdc3a186190c8e15ec69492f9a6da4dca765d2db1ccb3d842528f589457399451585410a8a3972515cf570a96398a002c12f001e02bc6c4868f0d2e3acc7168a27099e3aac06784a70c32191c7548e2d144e3aac75981a50bc637ac5158d2d1c96152cbb586190c8e4a747548e2d0e861cbc2988589000934b60238d2c94571cdc3a19399145615ec696c105140d289e2468a26825f003c6c4812f091a06bc696412f835e003c01e86970c2e1a1c30c8e2d1d56033c765895703724a747548e4b09325d240d384a5027e03d475080ad1d2e04bc45684e30dde34c63328eb6825f00bc30b861d10161fa408c823b04860cb41098e90800b03d409f8d31000a203440c8eb7023204bcc7d83791d39001630b8619000a08ec3358eb69d97003c6e0c7430e5e14c2696ce2d144f06946f5400f9b1200ec343852701fe289c0078d2d035e3704ba492de9b833aac75780af0d1e1a5c023804b1e3a392c266937d1d5134b60078eb302b64a4407f86970d0e1264ba48dc1016b509c0c0400f8a4e00f430c8469091a003c32380b51ece380c7598f59005a01f406481a902b6116479b92912d8e0d4c78c8ecb02a209143f487f52d420fc478040b5807a06bc7578deb1d5201f406481a91d42) (ReplayFast.packedGroup 6 0x146c486191cd2044c9aa8539249119a600281cb1b1200ecb1342f79b1211b417b80733185100e3ab88ec85ef36246e08005091a58dc0e5861905ee053c201804b0c8e4924b0a849f0fb214e43348e8103124d5458e8e5f0b3615ac7b0466988be13849a085848807001417b814f1b1211b46e0848d2c6e100c7a9845f3186018411d824f04aa585476e8ec51cfe0104018818926ed100e17b8d8908da3704002848d2c6e100cc6184590086053c030823b04aa0964b0a8e731cde00c4b0f440385ee00146c4848d2c6e062422c8043000a053c6c4846d091a100cc61823b04aa22ac763440388b200140a784030dde4e2427344038c2e186433242f78c2e36242368dc1000a1234b1b86191eba37c4b0a8e850312100c7ab804308ae0bdc33493f5047609545f38ec9115700c49bb4403800a06240e58d890c32191c92487d90a722c749aa859b1cc615ac7b342f78dde36246e08005091a58dc2368df12c2a3a147ae869708ae139c45588b126b2218ca738e2301ba5ad498c8403050608ec17b8efe9be30184c614deb81ae03446f94d47b21e3d6a648c04300823b725f3c14f029a3c525e7c031005a37ba513c03d000a362430c89f103a20aec412882b26b252e424f8647144e4c540188ec729ce3b12513c23b25da4e5a4f8d7832d0126f606c8e1e8e7b382471e8e3f06b71294aa74119805e00c471741139d163d947349777001f3dacb3f8f5a800b362408c873d001e0012059c0770421003e06f804500761d1430c861d0c361cbc08983f5137a149c23583fb00f20fe4007835b005602cc05f823904b926f61fa87370d1e1d0c30c81b1035a06d42ba87bf24920af451587450d320e9c343872f24aa26f458b8d650b5635f24dec9b91d16065479e49b995aa028c57440b38d32185c343861d042a02cc15a40058e7a0014712499b959a2b0c41bc5a715811cf608c80051b1220dc4cd846d0e7a056cc808e1331f6385434786990d0e1cbc70d82e131b2384415f8367137a4c64bd983f5154209545ef8e190562495470785ad050e2d7a4cdcd89000a20dc6e0846d3202384cc7d8e150c2e1a3c34c87450c321cbc2938e090cd654ec1278e0f06ba0b7c19b8e111c2a386c15f8367179d20de6c4811900761a5c3438133106e02cc24c483781be011423699010d2e1a64343815b26321264b5a825507ea0ac2099c6170c32324208cc0051b121d0c3978e0d1d6e11b4099990131f604644cd8530823336240028e0d02663adc23698c31d3a3a5c1238eab01b638b40a4802f0c3611b4022803b0d2e1a1c30e824f04aa3a4c7489619008220dc7578499010e00ac0798119101a203c98a969d253a0dacc758e4a906f15f46e041338c363adc022803b0d2e1a1c30e85271d5e04cc755849908be0374043802b01e603f409081231c964c64b1a81450476096c12782591d223a747498e9700620dac06d92868267185c75b8a731cd6149c757846d0c321234385813324fe138c6f586691d523a7474b8837032608ec021845902a226e24f2cea51d22280474980f31c5a1d0c34c87450e5e392c087836d2b7e5504750835f074e201c41983392ce204541dc8c3e9373034c498499f84b64a9a4cdc48d08d2138c41b8deb1d2e034c293885d1c5a3a745138149014a1fd4405811d065a58d4b0c48378c2e187414198bb31f11cf634b868701da5762059c61d0c36011404380b2826712d432340b38056003e3a18745036206b408740059b1200140078133016517fe352958e826718646c4849f0c8e1cdc3a1861702664b6c73285ff0a4e20dc0d985770bba1f1439e48378c32127c32392db0c0239922ffc7430e5e14c430c849f0c8e4b6c73286170bfe1cf6332870f9eca12947ad45ff8d0e11ac0d7816300761a3c34c87450c321cbc3e28579057a168499b83f507f21c4c1ad953b2cca2b2c2fdcab901462aea2d0c965130e028c4ae41339b1217ec3a1872f0a6220dc234849f0c0a058c30c86470e6e04cc2d9857b0b2904ce3a1872f0a6220dc23480ed093e1814282848d0bfe03b424f87430e5e14c430285050f8a0af41fc83f50b42018434c87450c2e1a1c30e872f24aa0e9c099835b042659e4b3289b9133e27c44f286ad07764eba2ffc6ef0e861cbc29881630c32127c32380af00761cdc3a2873d00f24f8411d9337035e1c3c2ff8f0111ff01f4b7a483788d2181424681ab008e02bc01d93db0272546a387c0af0d1e1a6430c82e11e020b04bb045ff9bfa12a470145fb9b121234057803b0bf6011c07e81ab27b517ee6c4852708d212340768619093e191c39b87430aee17ec3fa88011bfa12a42ff8e028bf736242938619093e191c234848d00761c3c3048a2b0e861cdc2bb80ed093e14145868b0f0b6e3d6470185fb1ecd1c3e29386190c8e1d0c39b857708d203b42ffc5ff0a0a1f142ee45fb819200b40ad80ed007a02bc34786990d0e11642fd9567106e394cb2392931c9a393c73484e304b60b7c72882b300f20a24160899a8bf7056c07686170c3a08ec03c80490e164e5cb2a830d042102ce30c849f0c8e00ec75484a509523aac7598469091a37ac01680c910021fd440580b30a4e3abc22c85fb1c96559c11d8be68bf702bc02380fd03724f6a059c7430e5e38b429881070bee392c0ac855b0b29003e0028d89001e02cc75485fb0c32))) (q (ReplayFast.packedGroup 6 0x255cc75849f1c82389c2f2814105ee199437784ed1c7e075c9c584de85ef362400785271c8905ee0028d89001e149c34386971c7a05ec24c870f05ee34b47138141023238cc06b8e3f08ae17c41ad938d09cd1c3e6c4800f0a4e001408c8e3301ae38f40bd8e3f08ae17c41ad84e7116620bc0e9435b9b12003c29386170c321bbc3328e4482f7001408c8d89001e149c71980d70c2e187424696231bc2391442e8e35029a05ec0ec8827269e02941418289317638ba0bdcd89001e149c002848d2c46378442e8e35029a05ec70488ab08d6177c2f28e410972535a0bdc0050232362400785271c66035c400934f2e0504666c4800f0a4e11ac34b8687023212642718e451b12003c23586870d2e046424c84e3000a05ec0688e0682f7288c3878005028e0d6c0bd470f9b12003c23586870d2e046424c84e31446001401d8e070e1e20047458e25008a06ecb3d88059eda5834734473d83763db21adcd89001e11ac343869702321264271835b000a17942ef80ef0e22141425c8f6c8e1f0344a9a949d0e1d0d6e6c4800f08d61a1c34b81190932138c71285df1b12003c23586870d2e046424c84e301de288c70394df093e1c44282411982322f9c00241198e7a56fc6c4848d1446003c293800500761d0c3a2811901b226f471f8e81008a021ca9a92df1022043c46385af0b3606f47b041198e7a56fc6c4848d1446003c293800506b638fc71481191c12276c4029359116620940e8805709c235142528e3c93b7362400785270c32539ca5c99111c79046630e8617295a3624007852706b638bc2468e3f0e7a56fc08c8a2308d6001401d87430e8a01140438a012b6a4b7c7188e35021e010411e814d31d638f422b954286b73624511800500760d6c022808725be03ccb45435b8e7a56fc6c4848d144600141ad8dfd10ea391c6c4800f01ce00ec235873d2b7e056403c82591d1521d607b968a86b700140a38047009637cc43a80051cba382c22b835a8e7b039c30e8617295a36242468a23001e11ac293800500761a3c34b87450e5e0d7c39e8bcf2b6a4cec4de8047009613344f48df31bfa39747058e4d1cae129419c89da9bfb001443ac14710ea041a6f9c005137a5bb472f49e98d2e1a3c02584cd008e00140a38d89001e149c397874506be1864c768df31d8e3cb472f83390e3a27a421989da9be717c40024bcf800a2f3c5f3c5f117cd351e22b931497cf3624007848d08d664047b24bcf9b12003c39e8a23000a051c30e8617295a149cb32811d14eb202441381d2944f047443ac8092ddd1cf66c4800f0a4e187430b94ad0232039c2468a2308d6001401d8e3f0be2036439e804702b263ac99d80791c7a38d411d804308ae05349bb473d800a36240078527091a38fc06c85f10c3a185ca568e2f1446389c39e96651c6a29d41228e3106d621d239ec005028236240078527091a38fc2f880e7144611ac01d95b52676012c71e84570e79288e6c4800f0a4e0014b1182f72b7e27c40d08e3893e3066c00242f79b12003c29382f7000924c630b861d2caa52b49cb470f830a5bf2334c18301ee59b2007c669000a067c387800f0266381a334c70f026619a2455c4ff31ad19a6387800f0c321874334806f01de08d44984669800a22ac0a78d890e1e11a43a1872f0a62003c30c861d0cd237ac6f982350476381c78289f12c7a49246a3964117ce29cc51149f1800a003c6c488ab0e5e37cc703861924ee2f3c30e8235047608e43348deb029e1d0c298803b11da01ec05f809f144e27c26f9c669001e24c67039655000a003c6f588ab029e185c6c4870f08d21d0c39785310076186430e802d1bfa58f49248d4719221f94498934f0506027c400807b00fe37cc96f812301fe0854c7a4df3808a3892334cdf3008e19a26f9ca751b12003c01d8df31c0e29d400288ab029e362438784690e861cbc2988619005a03446fe963d2492351c64887e5269e027c400807f1c4a29cc7454dfd800a03440a78d89007623b403d809f269e209c2f781d093e327c49bc4df38e86185c30e823b272e251c1094be7805a185c49887e905060a243fa92a32dfa39ba513c03d1c4927c64f88e24944700b430b87e912621fd4141828910024a8c70749f19b1218646a38647093e537a458c009044122ae6c4870f08d21d0c3978531001e001470080d111561fc49ac8f6b09c63bfc4588e2301a23c8477182c12b9522c63878d891ed61d0c3978531001e380400280d111564d3c413804501c622c409e8be704b64c62458d2b1000922ae04f880100fe388c5398e848e1f4cfc007c0051b1200ec246800f018e036406b89bd1df6011404392df0e1e12347b2470f9b8209640909318801f1d0c397800f0a610bde0c4819b1c51044e0cd8e3e801f0bdc6c4848d0d1e1a5c0898a731a5a58540258f1d099a3894007870f144519a678e804b001e25aa089cd89091a0bdc00296370cd222ac002834d02260624458411385ee3a2c45596471b12123417b80052c6e044a476c0471d75044e6c4848d296e001401d861d0c363dac089814f008e03f4513802b010e3892455cd89091a0bdca5b80052c6e00ec30b86190c3a186c5f388ed1156011c07e8e8b0056021c71289f1144e0aeca568f052f865932476c00503120bdc7454669ac0619a445548b1834239ea455ce8b0227) (q (ReplayFast.packedGroup 6 0x36c0998e5e803739a400ac1150266003c00a96b50232078200ac175022a00540078035000a10443a187450c2e1874397817b08de058c29a8085295a0a9496083590036049a042c00508221cbc3a18535002a05ec08a8175001e013cb71853903a604b440a8893030e012c04289572c2a07220f0cf05019a38920c3c01500a6001439b87430af606d4268818683a75b8c0b1846f0e861cdc3a2872f01e603e409383d306b263bc1039391318606bc74541879df2033470e417b800a104472d417587f2005208cc3fb002904563438697000a10442494015800a104434b86870926046406387430e8a045400d810f02ea11c44cf800b023239ac07c80151d2e033470681751e4200140428ea90802013c0298e3b2a824a9208ac00b022a003a0bac00b1d6d0466007800b02323aac0ba8115822a383406680151d2d05d600280ff02e905e600281758822239208cc00f0016013c30b861d019e036c7068e97022a29cca5689e4802b005475b4115806a187430d8f08815b1cdc3a1857708c658f2007c00508222f62005c0d1001e002cb3080151c0d002e00780d9009e001420886170c3218743978035295a002c4de86411d8e01140438a011e5a4b7c76f80f31eca02b40ba8e81023223b408a8e3f1e82203c19c8877124259cc0de8f112a66594a0bac61d0c2e52b476396151c7e59c414194fe823303640058e5f001e26f45008edf0c823cb434c87451d020eb40c38cd51e8102b606c800b0c3a003c30b94ad1d8e26f45008edf008a00d404392df01e6190402788331072203408a8e5f015a3d0208acf2d006a34b447696631c7e0ce408a40ad809e0db4aa0400b801e00540658e250016021625a804c8017003c00595bf008a58546968169006a005430e8617295a032c0278e691d9e05ec7228f3d2c2e3d6c2a583390e39020e3b9831d03a9013630c861b236d002e0078087018e013406282bb0016011401a92df01e6280400a861d0c2e52b402780511cd23ba47458ecf1e9e23b47228183015a0454403883f2a5e0fdc502404d8016011401a808725be03cc0078a01002a187430b94ad009a013c0298051000a00cc39b868f0c1a127c25c84b51eda3d6c7348ee91d163b3c6ef840111da078472287bf1e9e060c15e87ab0f5a02b408a8807101a227440f87d1107210d4042808324f25a542a485c311d6188c0bc83950fdd02b6722861d0c2e52b476783392c5e0fac79e401588e2138a005c00f010e011401a92df01e628040278053018e001400580c5093e12e425a80151dca3b74200854b023204b200ac7430e8a04a408780f3001e013c06380ad2c8a04ac515836b002a095c78c854b1e1d02b600780531032204c4508825015a06240ba8f590bca074a0bac129000a100421a854b14563db423784e2815b001474396e51cfd002e30e800f0c2e52b40438045006a4b7c3a187450252043c5008051057602b440d800b108e39c4737835b2a5d02b6079800f1402011402780c72c8a04ac29c8a61015a0db41b58f3f1e1a5a4c12b815d14363d12056c0f31db23b741b496931da63b8c12b80148017062400782bb010e02b4022803525be03cc500861d0c2e52b40298051000a206c40a882111260b141ad8ed91dae0e3c0ba800b08250d6e1b6836b1e1a59447a742c59116211c1ad82c51d8654bc76c435b9dae54bc76042c5871e0f92090d78b0255046640c88a10869003e06b8deb06fa011416280d91df6003c01a808725be03cc00284110e861cbc29a852d02420d6c08c8f0086b711bc043804f00a6031c002868f0d3212e42fb8957018a3be416e84011dee57ec2098eed0b2a22441b48539102604c2162c19b031238ccb0a8e72823317940e988251026591429c854b14c23be2007c045006a021c96f82c51ca234b47398183001e29d4a9a400f9ca206f42f28f00800b36240028119001e37ac246835a82f73a2c39e8e24801f003c002817b0227051c0cd81ce801f00140bd8827033636240bd8005101254d400781d9020e044c24684cd1a5a17c472f44cd801e00142f88e808227003c0028de51bc617940dc8e02801f00146c4800f0a4e044c2469623023237ac0bd814709be1334b7780051b12003c2939623023237ac0bd81471012076408e8df7065a0cdcb1a8dee899b00146c4800f0a4e044c2469623023237ac0bd81470999137e0028d89001e149c089848d2c4604646f5817b028e2174266ce0705ef5bbc0ecd34f101254dc04f41138d0e044c1ad86970932076426f817b000a0bdc0cd804308ae133226fc1190c32187411d82352ca91336002817b028e19a46448e8b1a5a39a217bc17b1b12003c23580051eb6255cc75880483b33d94089cd8931f6185c30c866506b600140bd8147005e3624007846b0a4e185c30c86ef2a7619ac030823b049e0bdc3238c9103b2202c3f484cd08ae044c78894cd1d8d13360bd80051d8a3c3c0cd94cc83b30d6c002817b028e20a40cd81d886b7046400280d901ae3bea17bc00502f6051c08c8d89001e149c24f82f7105222b426f81131df6035c0ec42f78d0e362434b8499000a05ec0a3803b0d1e202c17b84cd010e4b7c07989f1022d0bde40586871b12003c34b8499000a05ec0a3803b0d1e255c267808725be03cc0cd811682f704646c4800f0a4e11ac00286170c3238cc06b817b0c8e) (ReplayFast.packedGroup 6 0xf644cc860d12020f5c4d2871d13c627041da8978934b01a4334806b10ba137c337876713321b5c01b874f0d4a567437995a907c2241c4eb88d903c2189a480c6691332183440f806500d20c544808a4130fe268a480c0690cd201ac42e84df0cde266430689010e3a278c1f097e8920300e4ace919b07c207d44eb43d990ba19a44cc86d70c1a00dc01c83d507b2296c1ab837512021d9c4c589fb0e1e26843a786a505d256a24c5c669133218341f180a3142e268c963871c9203217452d83d913321b5c4d789fd143227a4c0b485d8c1a19a453b8999006e00e442e83f307ee0d5c4f78a7b0ea21834b8b89fe91571b0c24b485d8c1a19a453b8999006e00d442e82e913625db41fa83cb131628741f08f8e90bb18344cc8a7b1156217448148ab915618343348a7713321b5c37948ab8c1a19a453b86a913625db445589a514392176c4289fe8cd3183448087c9138a26fc4f7885d0f921834334899913160fd47df83e313fd19a63e4860d138a26fc4f789010cd221760fa885d14d119a630687c9138a26fc033803900d20e24334919c938b18343e48901006e00e41d88a7b138a27bc3b1926313c9271630689c492c326644b097f1130927161968a0e93830c6ca6949bf9332240413086d70c1a296c4ff95b9143926ee3a7878492032404306803500721f2448489b0920318343e489b114f6183401a8039134a240450e49a58ece0ec44cc860d29a60c6c1e989ee87b300dc01c83d9311a5db24ccc81f0c1a22b44e7494d87ae5db20f0c33303c123961db87b4915700d401c82730796578a3dac3e11389183630686ef11ca1e74c1546238ee229ca306c60d133226ec31192bd1349188e3da92bd129a0f844558622929b207c4a648ab806a00e448047b5915619c43558a75006a00ec9af881f00ce019401c806900d6217495e89c9145a295c2df87b5127a21ec5308901142922ae45592bd13c2169c4ef48ab806a00e43aa88ab138224f43ee87a107625dc49dc48ab8ece22aa4ddc9990c1a00e44f589ad095a1b0c53286ab137e26ec3b38b46937f207c4e583e313f526ee3aa881f13961b5cb878503142e0ec44d4c2732cd126663068039007626ec35a9531133126964d285a71351266640f8a5b137e0ec41e98a530d7226649d889c584ce4b124dfc0350072242452389a09377183452389fa8c1b207c01c860d1376272c2568a650ea64ea452d8a16929b25342d689c49377217440f8a5b141a27244df89bb0ea628da506c6af0f521b5c13092bd0c464ecc3d8c3bb0f61188e50885a714191836357881f0c1a1dcc31189cb13d60f8c36b87553005188e4558623141749744fbd85f126522ae95e88aa8c1b27ec31192bd24ba24b4922803500764d7c45589f70c1a2882311c6af0f52207c033806500d201ac4db89ed0dae4af43118a0b059529d642e89e294e716f43d749c1903e00d401d97c525aa1b549af89c094c30f84a434a5b806e00e43b183c924c5291e3b18037006a00e452380a314a6498c4d18909142d294e1e983c91345291e01a8039168e26bc1e98908948326c426f89aa946f1dccc164a2f807200ec35d8638945713542034a298d921bca512c1bb05b5288e01f8c88940b1d8c1f797ce94031b0cc6349f1877e26124f4c3b91309279650e80a313fd207e472881e93b70c1496749bd8b725fe2445c5bf1441207e40f87a9115a1f3c9ce888b115524862df86d52b4922ae4568a7b1662169c523488b806a00ec9af88ad007212b445586b9124228a44d486d511161d8c4f0860d07820b2a490c039095a22b401a803b26be22ac3a68767006e24843c1857d0a5d248601a803b26be247492285a70c1a288451248ab8ece00dc01d8a5b14d226c4517874f0b7e28844a0893f0ff623749968783256e27bc2be8a370ec64f1a40fc81f11562482472c037006a00ec4724921915a00dc01a803b0f9e239629788b38c06125243bc067006e00ec0358876915b019c01b8035007601ac3ad852f0a6a125428a95049157207c450c88b0eb629fc95e8a530b4e297a445c067006e00ec035852f0a6a4af4ac348778a5e561c29a485d807200ec3af86b10c711d663ac849a9073183c9b1482f8516466240cc067006e00ec035872b1031207e3e38067006e00ec03597a9103d20863e28a76903f1654297481b8e661eb240cc7390efa1654299480ba2660ce48ad4805806e00ec3b198a10f5b1d1c29a47ab8e561ce429a475988f614120c2cf8d20de0614831474b818653bcb70473d851a267238eca1509be2872387c9f909be27fa35cc6ab0d5e26aa334c9ff13de0de453d46418e9e56ba306c60d148216fc512462393e627842dc89de8c1b16e42e28a2889c700dc01d85890a5d137e3ac86b889a30124022869f0d260b92266c17d0652526a21ac2c105e1104e03780732c7e49f21f5d2bb28f608c21d6d28b039d0e5629085290e910df61628aec86b72bdc162c5a715d5078619b90a682332bac08c8aed0eb6169c57b41d38eee542208cc119030f1f1c57c411982322bd20bac6c90d561d9c0ba930e82331f3408c417592820b2cac687fb2b8d04663b18abb0eb62bdc3af8aef15e65c443a58ad115d60de41f195832b1a2a8c54485c530a62b9a042c7cd15e5006e00d9237094a48ca00dc4a9094e48c200ac00b002a392c00d83fb1ca2)))) (q (q (ReplayFast.packedGroup 6 0x1b3442449a5808626924c5c36d131510d6066843483b303440ec49f981a22f0a4fac32126fd27ce3c7983c93e31e3c97441d58ee207524f7c5df26dd27b63a7989488071ab420149cb8dba272a43ac18310e927ae3aa98da93d31a4c9cd49e78eaa632a4f2c47b2c71278e1ee8bb28a1f032cb4044798a1e11e230dc61b31692786364977a93bf0324ae549dd8ec650da4ecc76323c90d663b1835886bf1d8c1af49d78ec653e24eac30d07965caa4e8c763226d1c963ca872490931aa442449cf8d4a5ce24e6c6933051272e23d979c8e431d4439049c98e9e56c24e2c7932f2526fe3a892fe936f1d44a4549b58e9e562a4d8c7672e4d26be3a89716935b00ccb6649ab84de4b0a4d4c2a129fd269606c8d4693470f141e08ace8ceb1f7443d831b2aea19d41cc49a18d7a1d7c21484ad03e6080c1a09493133b005c214851925f64b8c054849a93335fe49da96fa932717b48c2466b88da10a433544c7898e1304350498b857e08fca91435d8ec60d724c2c49b093211a4071850493030a2c0c8809c92fb005cb424875819621d2495c149032e24ac958497984860afca97494d8802115420a4909805a03243ed48f3891a14ba456c79b06425712455c07100de19b243bc63d11e612aa410c0c30dd64fe240fc7670ede3662402c45b24691eb6352876b0afe25f23c4c76b0afe618200cc08f00311cf6b7b81308d730beca3d82db257251e2334c6a904c20ba41474507802e1d04997930a89bf0c641bc84de89c7008c013818087b3038ca8642b78d8609d405482b28467023c0c0406b8ec60c941af4069828a04b2033c27905b9019600b8047270500ee06784a5016d00e61b49676802f08cc00b8317140a628201bc6850d2a0ada00bc2330ec600dc01d806507b2019c00b87c71405005e01c801709c64e9c496926d00d224cc46e880506ea1d4cb6a4069903e273448989fc80cf08cc3b188768073005c2718039274e08cc3b18037007601961d887ad2f9d00e6119882113ea28643b6880506ea138c00b87530c1e1e3c3b18037007624cc46e93610a0e1e242be8532806b4eb49a98912802f20841198763002e28bc50a401784660f6440f806700ca00dc01a8017007200ec034806b115a1ae4a198a6d07a619a411889f906ae242417383dd06ea5c8c53297730d9a1cf453146b9915a138c119803900761ae4455953113560eec4fc8913110624dc53384c509c522ae1198763115628bc4d548ab8d7222aa402c805046522ae27183bb115a2534482896112f2244c44189370f421d344558a6692f327e435889fa92c31b3417486f2929b138c43d87dd12261e843a689fc915b08cc3b1881f145e272235cc4e3046600e401d86a32a621ae2455c039007608cca9886b109c621563a68b469043296c119470fa02e0b2489e46698cd208ca271c8ad07b229fc1198763145e2084456881f139e08cc27182e705d226c4334c3d32ed9138e377806900d619bc456881f139e1b341ec8a7f0466005c0348a5b143a08c44ff826707ba5dcc42a8a7084670194035870f0cd208cc3e384e284671c3c334806500d608cc271c505006a00ec24a44978d3e125a119c233115624cc46e84e292030ba49e644e3915a0f6453f875507b200dc01d84e30a5e29f451d857d0ed61e0a455c3d90cd229e44568a7f04661d54c6589928e1f0f6440f870f13a219a453c88ab136a0ba4480823291570f6438788ad14fe264c45585ad14bd22ae01a803b09d611ec4554901915a0f6453f86a7103e2744366925d2af624d2450c6a710bb0f74b874819a0720b048df470f8f8e1c3a39ec7772e751c763a8975e84670f644f987c704661c3e40c97b084670f644f987c713c219a44f5881f136e019400b806900d614144ec84d90e1e2774a96823313ce19b48e9821f13a91c3e1ec89f30f8e278445689ef13da19a44f586a700721dac2bf897d095a278a334c7c507b22282306c369239d0b3613382cc89bf1d5ca3a41e183c2481419c909c8037006c8279051094641321ecc85d0e1e18341ec89ed07ae1b04b3482731432137c1da898489bf266442e870f0c1a0f5c360966904e628641f084df14ce19a45a386a52eda0b9c1ec89ed0dae2454abd887e8e1f18344d789990cd21c3c30682e9168d1c3e1ec860d13da18344d7866910ba18343878065103e01a418a803903ea1c744f891928e3b217401c80351f7600dc83c83b1079a0fd44b0819722611c3e26f8a668c1b0f6442e84df0cd2266440f806700ca00d401c80690e1e0e24306831513160f3438e8a651356278c174837923ae46441468fcc8e3b19a44cc874f0e3a1cf4174971713391cf60348067071200d401c89eb135a07d41bc919d05163ef238ec66913324bdc49f88dd07c61d9cace89eb06f226ea306c70f014626641f183d910ba183436083d72eda59a4173827312f2567438e470f90ba24041e6870f0d8226a2387c90110ba18344cc86d707b21d9c034866900d6137c33783cd129a019440f831513021c3c01a80390e9e1a948cd95a91fb247b4199873c930319a44fd494d8cd227ec42e82e7129a266417489a0920301a4334806b10ba137c337876707b226643068037007225e448082e705d2253452089a3133a1d3c1f089c12e4e0ccc19a908292f31d9c3348999142e27ac4e083b51301240642e84df0ece) (q (ReplayFast.packedGroup 6 0x3b3e39d87c508da5ec437497a9281e52942108a77017e09ec17083f306060fdc09283569d930184022804900ba017c4ae98d107ba58cc16d87c525053b0657183dd156927c63e18b3a872f3b041ef839707620d241e983d5153a2d443578b4f0e9a1e8449988dd169e1db45a8874d0e8e1ccc9808782872f27c41cb8ec7a4a61f3a4f8cec107be1f245a88397166a0c8476146c18d6e1b043e7496d819641021cbcec107be077c7638b4f0f962d443a6876d07ba2adc3e68b4b0d4e0c843a383171d922c2c3658d2908ee0e5c4b68a9d04c6640c3f1496d8e8e1d1439d874104de1b0c17d82b106a20ff21cbc74d071e0e5c4f887a1167a25b44994ec99d820f7c1ee9753156d3b1e76083df07ba2adc763975316153b1e76083df07a62a7413183d516a21f345a583210e8e0ec46948ea32b362cf2760cec115be3b1c3e68ad89d8f1d74762cebb15c53b063ae8ae306423b0456c8ec38b4e34a2760cae10eba2b8c57283e115422b5c57287670e9a1d1c399975315a65e6c4a0893f0ff62374c33840515b53aee2d38ad69d6725941dd898e92fb28ec96c416182c203b44be4eab84de3aaa757c31d0d8e14f2755c6170d7a1a82283c7450a0d1ec613187b09d5349b4922831d07be56aa752d25d2f2a24d2751c4770d9627c2750c6c91d213a763b197d09d271abcb034e9184c60eecadc4e87a8b24bda50dc04514353a160f3820e9d031ccc3a3852c9cff1294a73955b086d39ee047809505c139d623894d69ce707142b581be9183053c4604e718c624b9c28a874885ab079416a80490c624a8c51d82949cdf1e3ca254e6b80e6609a723c60f06361e543ba9755265907560b781d49c7f1bac71f4b558042391a5a9cb5316a939960f682349cc70f745724e5fa03e451416091529cbb446c8328337220d312618d831d18912d6e5ad8b889cb72c3c2e18b1c981330242e18c109caf00940934e53837e070c06185dc9c8b0c6c7224b5596aa2e42728c2e90599393e67c85b51a0d2d6e5bd83dd16b5059e0ed816681c3038403c4e35857238d2726d8a30301392e0f782811c8f007c1954e458632325a720c049049e01e271fc0c327dd38f60f482149c770ae471cc7491c6b505c0c04bff8d9a1b2c3638bfe99a3068c0ce907489e742b490b8feb03463342278c4f309e201e2719ce330b7216f462f4e3398d6170c6304dfd990231dc2da8c68905f577c4178287051a3f5a417c82f1f8933468569217235e37f46684afb8b86171457d4e3187c62a8a717cfe5214a065c8b44d2996522bac1ef8ad699a30ce45424c3f89b22af24bbc977187d2ef6038807706292d861448fe29433286481382891ef12d565aa83e316ed2d4e5a98b60977700cc018802d1f812ee65dc8d1319a20f746134bb997722fbc1f18c9697730f841ef8bde974f1dcc1b749ef9a524be44f78d8c9707327c18c8c5296c32e0c1ee8b6096a70f841ef8b5297171d541db97d496fb0ed44e04a93a34a47f419b909e91732a4c5dd8b7d11722ef45dc80a32b862e2a549ca930b562e9a713c3a9075609fc49d4bb18646084245cc8b90f8e2ec245cc7c31c4e2eea38ccf170e3222e2716c6472f4138a63a4852d08220012713c5ad152522a645488ce8a7b1dac96588dd290218f429e87829c4b0ca40be83a89c471d3c46c88dd0c4e1e140f9837506b1387e85283372355387684f909706ce42123c3c3790eda1e1a70dc7c91b4538662de85c31b153856c2585309c2712c42ee4e118d9e1b24a2f4e0fa9ea54ec37d865697a30a1c707497792ee0f7c1f18bd09c1f033412182c305e249ecb24426b84de09aa705c0f731c1262e4c596be9c131d7c2984675876e19d24fac3c913e9048646788d311061c92004c23f2a461ffc058800700120482703c4a7016d380e1f094a29c0309441ac4dff8aae17721d0c31d02de0e826fecfeb051a46ba6fbca9915965c3457a4daf8f8e36ba6f9c1512d3d37be05e81dd038d37ae0b78b0a8c97192c93b4de583ba076c03c4de388fa103a6f0c127004a083a6efc0291b1328bc2074d478d761e6c35092d904fe510c0154d4580ea5d0a696c91b25c24b72506c3e3141925e601880412c3a25e266ac14306d227fcb7b928e8a1f0b0c28748ed847e0dac19a954a914f08dc11c80770052112a255c77508661b442e084770a12229c2554017802e23b250dc017143529be00b8a6e9937005cc854c91802e5532644c01729e131f600b96ca97cf005ca614947802e251a5e7c01725112f0e00b97de9767005cbd64b85802e60ca53fc0172e9d29f600b90aa94f7005c9394501802e140253cc017254129de00b934694eb005c99d4a73802e49c2538c0172c4d29b600b961694d3005ca124a67802e508a532c01724cd298e00b946a94c3005ca5a4a5f802e4f7a52dc01727b90c0e00b830294af005c9604a53802e4cba523c017266d24ee00b893a9483005c97a4a3b802e4b8a517c01725f528b600b9292943b005c94b402b802e00aa03cc01700f1283610f8a0c94330a2c1438f72942f2e145cb83bd15152856c2083e307c2326a508c743278600124dfd70b137e2472507c7992fa509b600b874106520c9c139826c941b31f497093c8940b183c3ab83191221280e00b846f265127fe0a1812a89c3129c2f184e1249a5bca4fec0e12f5527ee356985a9093) (ReplayFast.packedGroup 6 0x3812407c74107624a7c3cc869d0d121e6c3cb82b5149a203c702c5b90b7e621c69f480f9c0a3c0c78d8e891c863d3414583350292203a73ece590bbe0fec1d88e771c421cfc39a939107f21e643a086910d121e5c0ee960300f20d6412a8e669cef1e6434886890f2e3984733c7130f9d398639f873508e6119c2b84e598e6a1cfc2ba8b910bbe3964293869b0d12124a72cc73f0e6a15d41fd857b08ca38849c887990d361a44344872d0f2e1f3c38985350c8e197caed80789c9320bc5a94c9f87da0fd42f18f3897230fb45c885e31e992e461f6869b283a1a44264842b087a1cfc39a9391099e037c7108079261206c40d68e6112ee2e441fc83f51cb23c2a5c8c7990f36331464f83f51cfa2b924bbc7990f2e25dc1c78e49172233941de8ae497230da41fc8e7692ef0ec43cc87410f361e5c1fc9919320625dc5c8820706b139863cb85e31e9a399c73083e107be352c2d38be49cc31e6c3cb8af114260db4727cc950b4e3272710c73f0e6a05540b1857487e30da41b38e671dce055472043ed9ec61e643cd83f1036206b47a18e611d060fb478085b70b7e341c662838f1dfd0fb61f881ad1d0606c47308f431ec61e6434d93091bd638841c78f2f07da33140b78ae487db0da41f64e219ec637ac73087990e7e1e6c64f8e4f06da0da42128ee128823c4a6f5c79b0b72352c64a83e317d9352e1ef83e117b90fc67b1869b0d221e6c2678efd03563a0c7a183f11a9616e465183df19cd352e3cc879b1a8637ac67643f19dfa3d0c0d58e831ec6177c34d8691099e352c71087990d3a1e6c25485b70b7e3d546838cc50abe0e3c1ee8f5f297e30741f882e09dfb3d8c34d8691099e38843cc869d0f361e5c78085b70b7e341c6d48b29077a3cbc1f88efd05c23d0c1618c1c9e033d8c3cd8f010b72328c67383df1e853c063cc8cab0f3633b43cb8d5d1cc22c2c7a183bd1dff0da479783ed87da3c4a1a5c76306961d2277dc0430082450a77ccef91df608fc8e14efba3be3be6120824723753bde19a8339233d3bb60e7935b01613ba6a8e894c9dcb03fcbf94e599e460da472c4ee3991211cca094edf837215c2442c2d3049608c2407c18d2f020e3c4078885078d0e0609f836900725bdc1c04edda8a200aa43cc185033a21e2739c77f0aed37ee1bc821f174d32461d483ab19221cec34a978e99234c349328c90954b18444df4191831a06447c24185a7420612004c2c1001125960518b4a8b2f2c0c9d68aa489f716e458643978f862d3a0bbc3211dba0c843a3873302ee39cc577417786422bd43a68dfb15da0c944b2832314762b441cb8af90ee61e3c1be8747062e1ccc30786ab0b2e239c48e986715e613ec35a81768b2f1dcc92287ed11c6165c5754e73895a10a4a684ae9883a00aa1cbc3211bf61f1c576437d86420e5c568837d15460f8c57c87c315ee27c657587c70b4e2bb21bec321072e2bd41be874d0e9e2bdcc0d8aee86fb0e5c190837d15d22b4457a876d13e22bcc3a387331ce62bb43e38af90d9234a429f8941127e1fec46e840530ce2bba739c39706423b741cb8dfb86420b121bec321072e1d7457b837d072e0c8457a875d15ee1d344f88af30d4e37ecbd48af90d922b444b28323064a1cec0ef85cf1dc639cc578980f1dbe241cae44e738dca504c53f80bf1cf639ca771c2e71dca2bc477194129dcb603c48397889dc7173c0ef8a7f087e628c09b83029bf70c841cb97a915ea27c45798dfb1dba3b7e2be8af90d922b443b686a70e9a1e0c492891d11be4914378930f0bc616245764dfb86420e5c6fd8edd8eba2bda6fdc321072e27c457997a915f21b2457a896506461d1c39d879d0d4e1f3c0ef85cf0aea15c409b970108ce0c0cbe682db15ce02ec03c95151a520ec42e282ca955f04dc0b349f1872e0c842a8c7c915ee1f341be43978aa21cec1cb97b10f8a1f1c55797a90f8637ec5a68b0916662d2458c87ad269a27c26fdc3970f8e1f0c6fd8ddb9bb62c926fdc73b072e15443e287c7155e5ea437497b106460c943a287411bf62bfc5978975163a1b2c23b8a3b269a51dc5959819152137ee33b8dfb0b4e2c343d685a7269a2c7a76bc5a716413b26bd88ec8955f0e5c39d87c70f8a5ec43a387c31d823b5c2ec952d0f7e1b145578ad315c22b7c56c8add0e9a1a9c3b4897b120e4b2cabc4aaf87ba08345588aab154a2acc55786a7301e3b66483897a9daf0e5c39d85510f863b043e387c52f623b241ee8b009d932b4c5708ad515be2b643d6934d15b52c06ac08aaa8aa315441cb87c529ea15443a3834b0e6614d22a8c3970e763b243e397b10f2a3b642a88ad515c22b643b58b0115ad15461cb8ec90e763b643e397b10f2a1d1c18b873307ba3b5c5558b3115fe2c3ca3087c3163a16cc59985090e9a154459685351d020494a0685949db31cec3e287330bb254b43df86650d0a18e276bced7161a1f0c2d38b189daf1cec3e297b10ef23b5c5918afd164a1eb42568b1e9daf1cec3e397b116021f0c6ed4b018a121f1418b857f095a1f0c76c8ed716022c243a987289db3169c5a44ed78f5a169c4f84ed395a62b6456f8ad515ae2b74767c4d909553b261cb873b0f8e1f142368ec908225ec47678ed315a62b8456c8adf15421b6426c85ff095a2b6a769c3dd15662ac45558aa50d9613642ff84ad1559))) (q (ReplayFast.packedGroup 6 0x136462c4c41988213646224e1d865200aa1c1d18f1c3a0e0c801d0df23fa0db48de4ff98d165e327f8c1e12106468cb6b919a9b13051c98b4bd1a0ee456489d917522d6409419c8bd09a9f3624015414d828e05325cacb3109b235645ca8c0118b2213c6a74fa99f5248ac895838f244105360a6909c9fc7056437c859500ee11acaca97090ebe084a7ebcc39180630ac60789ed18611f963f2906920da0ccc8374efba0ee3bec7f191609f3b3f5c7ce90a1066e469a7f5c1592dd53f8e0a4966c9fbb461480f84a922f93f5e7ce8335066642027e9c1e123593f365788cf7123633aa7e2d09323b60cdc8ca4fc18d4e2a0c7df44ab9806303c61884ab18353efe3aa98c09f532bc467b8ceb095634127ced1a121360ce48ff4f878086010401e902c9e8f05044d64f4388e64c4a319c75f21c61eac29a87bf0a2a1a14a9586329e7b1d7cba182030a6a63445174f2fae1253f47a348059e5e3e1a04fc8052476115491c409d904a209c409934f013a591400380f9013e3ea273ec0431cf9289e123824320f5137679e9057028641b21bbcb370b2a01cc0dd83771cca3be21bbc1f71dce2cdc7ce8f2f1cca288c4c58377144e13747a14ee7a1723b9c907833723653ef6239866f294a01cc6954fbb847608dc77c47f78fee41da7cec141029a4392698c6ef0c3234c2797c0d71e5d3e1e79780db01a63eca08ec0d9100a04720ecc80903b2041c7ce4e219c42477c8cd8337212900c60178031005a3e1a0fbd13b22c2456483b833703ed3e66377866525523c168ac8f4b01a63c147d94f978baa030c7ac4f778be217949204f7383b2209a3acc46f0eb13d5626584651ea93c3e787917501ae48bc857960d21e93a0ec2f887c9c1705946a6c253071134e674190949a571194995480588ae201208ecf23262e073c20c811d104d315e9548e0a954b3dac7b984d918ae34ac69c8d4f1a9a14245524f739ece481c878836b23913dae65d85a719a53d9e7b390e106ce434a7b3c36906da47027b2c36906da44fa7b1c5db2cb1390e23780e91c86141278ac3391e293d7e346988e823b202408e4f59977a39ac2ca4deb8dde202c7af8deb0cda3d643324f619d5a209c40481072a6a42fa7afc47308de202c6f54e6781ba021c7334f5d81ba021cb5b80c49eb31d7caf34f57abea03ec1b0411d820e0472406c03f101937ae8bc92a91bd53d5637384cf0903132c240844c944700fc5114f5381ae03648fc4f1d81ae3c724b6c0d912d93d0687186e927dd3c1606d8f4090173c1478e411d901604727a7c5d50efa438c7a74f23828e3c8a7a7c6470af521d62f888749e973d2c8c34e0ba0ee4584863913b220a45d41b48e0a9e9b090c12391329e0b036c7824f4b9bd6115c8c042159c7a08547a3c61d0e913d16122919a8707091419b83828817102c2244a2380860104868480d808200f4802480b9e8a432419c90de8fcb202c19a83372269106684e824521050dde1bb84dd09ae106419b8fdd2f0a40f220ccfc72f0a40a21bbc7e506ee43940838809104e10621bbc24506ee042486647e5805e288c3f28337200e3e64400803d26f11f96511802f1f2e400c01e81d90fc91fde8638107101a1fdc81288011f713d1619a833721953b7e76f85769e8700bcb2f4f4181b2456279fc07d2d493cf60a48147027e430279cc45b0829038602280e09e6f012403c4f33840e0e141ab4f2f9e5e034406c8fd29e5f3eac06a91529e5b29049374f119e22405c0648faa8b5f166c2d74f298be242e2791c14d02824162790c04501ba01e278ed4bb20fe40ca78dca0f1e331e5c3e74f15828e4acc0e74a27828e289a789c5ef23e93c4606880cb1eed38868ac90951c423f6237cc4730b291bde37c86710ded3c3e7e891f1211e453c86c91ef01aa583266dc6a70e9a336a786c6890d361262785d3a70ea64e121c1c1492a920e0a784c27b27c60b7a782c0cd203d027604e8f9d05124332781c04b08c201e2780c01f02753bfe732927706bd3bf6507868f0f7d3b9e85c8e211fe13b863b18a1102ca01240f28a2f1c2a0d442ca8ecd8efe49da4d2c9a5216d3ab60a381ce9d1317c42f7923e931742e483b905d211242bc06d898a9d07035c82e9083216242dc0a08243135939f601e900883ef3ee406981f69cef03340698f7083ef44ec8638fb904860a240fb8a22881b503c224840d0a69399ea3080c49cb31f3c721c5d50b2938ce30e86870e8a51941ae4e21828e4acc99e4dfd857e0b0c7fc4cd582b204ea31fc0f919a902767ce809d217d0036006863e9bd741dc51190c6993f169c2d68b28949b1ad4a93418d831a293475685e31d692e462de85b5165129362f285f11ec525de7198dfc901f165429c861f921e529c08343f188ca157c1f6c1590b2906362ef861f031a1cfc39683fb07da11b429643ed8f321a4434487971ccd063630f83ed07e20fd430f818d07da1e6434d86910bbe179c4f78f471e66076c0ee84c9099e4c2402581ad0362203c03c461f8bbe25dc3cc86910d121e5c239861f0f9d25de0c685df2a35203e6f5897687e317b47b4418d993e39640d587990f2e177c3e787411cfa0ec42ef873f0e6a4e4471083fb1cee0fe494f8b910f321a7434886890f361e5c389880f01ca12ec11d8255056229347418f1b1d12390c7a68ecd07e206347054e838f36) (q (ReplayFast.packedGroup 6 0xa942fc8fbd029a61b417198cf0f7a1e642be821307f2546c0d981af036a01dc235926528f6206c9e7929f046e125477081f305560a743508475154a1a9460f88e711b2310445789071da63c8c2cb897b1661307e35297330c4e3ea43ab8c1e98831a943078bff11ce236445788f9120e24cc3788c1f13ce3f5c1338fcc983f3164620876d16c92a969e78f6b154a307c6d58d09114231e2770d5170152052a150d109032a46b2109c11d0dde0a942fc8fbd029a0b8cc6787bd07fa05942ca846b092a3b8440d948500ee1eec3cc8213054206fa770c7991ec6021c7ae826f25023b847ab42a187fa05e415083889e472d943b58769162528065958b3b0b4e2c7a150c7632ac5084e03b80890f1a052c0c08e152a2e00943b18212823b05e415287bd0f320bec08e86c32ac9047615285f90dde0534c3682fb060e0fdc1fd82e71f7a1ef43dd811d24ca0a84a06940b07e206fa150cbff037e0a66171804702b201e4235881b253e3f8c4e982990d4a1bcc48388d911ba0a843a7875715950a8631381e115862b2c95b8abe85332b14b5c8fd2823b0bec18386ef1f7a0474a06940b2ee611240148230823b06e422781790dde3ef417198cf0f3215f408e846b0a4a543c2ca805f05420a6424842a18d86126452982b2823b0bec93a86ef092a0a842728a2313a63b4c802811d08190a960a682a502be149c50087c705c63b442ca940d1e464104b2c808702964c9c93b95169e47057cb748ed103924a4407f94270302022424a4efb8d0e1a6415a4e4382be4abca7d839494030a940af96e907f60bec74746338c66067c0d08fe68c673ee40d4916a854b1f1c37782a5085218ca152c2a5029a280469cc16502c60ff2500c7c70dde0b8cc67859508d634e450084949a731f1c2ca846b0f56206c37782a505c6633c0a68e431a723bec1fc929f03921efc7f194789df70b8c2ca846b0f5634e40e24e438dde37aec678494854b0a941fd86ef0f8e0b8cc678deb0b2a05640e08a010d86126423f82fb018937ae3e386ef05c6633c23587ab1bd6399c24a4deb854a0fec0e242a5a1c60fec17386ef0f8e0b8cc678179029a54ac6f5841108d616540ac8e43054a023cb4393270189390e3cc829909221ba4bde42a584d60a947bb8b3116562cb436397589bd71eac24a8d398112052c62bc6930f7d28060bc87991cce59643dc87ab091251da4e9c9d30342066c85349d3a2d6069c83b480d8d1651123fbc6852fc9102e5179016854b1fdc135c2a504d6069c0d48f84855b1d4448889d2854b06840cd819f1f1909ae7d781a520dd05363cc86ef1c8617e43dd82e3319e0534294852702be0f4c09398e9255d05363778e430bf21ef43cc817904d60a94156829f054e12b42488fbd0816203422785f90dde0b8cc6783f507de05344bc8c571ea63d8469c414d889e1bbc17198cf02b206f42ca947b013e13944bc813b2b8203cc7c38ef914023c740a6931694033be44058efa92f325e40cd818920cd25e683b818f2209203613582ad053e1bbc72185f9054e12b47de880d08175034205480d82f2390c3de879904d60a7c2fc82e3055a5b1424882a7095a113c3778fbd319e027c15281bb28f606bc0dc84e507de0f2c0c080250472203477c84dd12f237ac78e931692f3137404f897889bb3c8c26e497992f2066c69c49799df2202c8ba913b22b245244bc840da2ea3d9486342b38f324e7a154c79905370564ab1426b9c8617e4500940d0b2a01cc3dd87bd0dde0fd41f99059055205e43cc81bf20da1d7c35e840d166e195c135829b29ea1a840498f3c84d71af413582b2a0db06fc2fc940d0dde0b8cc67940b2d1212524c5cf611315280672185f90dde54ac3dd87bd07ea0fcc82c82a9037e4d341e9906d264e09bc1b08a00889f1194227506d8dde0b8cc6780c501261e2a154c3cb055141a63cc84e30892502c3af86bd273d3fe614d943485530b8c0bc86ef319e1e647fc82a92fe6042c82ed50f09293fe637782e3319e3fe282cce430bf21bbc1f983d305c6633c7f18ff88b9744148c390250b96463282bc15f27ad413e0ac85952c02385281cd0e30dd26002721c7c705c60f4c1fa83cb20720ab414f904f1c864146b0181c29c871bbc0e181590b2a390c23587ab24c21efa827c7990112060407f810502f25ef4374946109221eaa81cc7c72072413629390419da2125281cc7c70dde0b8c81c8739207940e63e383f52072410470a859502b2070a7fccff90f15410637782e30e5640f64e687bea0731f1c1e583f307ea0f4c171903d2072385482085950e760564a3097bca0730b8c39c96c928c21efc04a8685207141063e386ef07a60fd41f983cb207a05e4871952b05c61e6470a87490b2a14143dc8073269a1e2c3458ff92b9a5fca81ec2e30e5651843df86850d2a40e61598fe32f791e3604496c88c9f543c249440b8f325dcc59b840b0c9d1e2e36184988e2b1e2c38a878ca067066c0cf8f92a05b5bac0e35029834a3eaa782d0771e0a2dc60d28fb896db098cb274b658d4a1d3cadb986093db2d9c45c8b7116da27b45b250278d92637240cc3791032476280fc26307763a8a80bc75f316600aa804c41d10353dae7b58cc6a00b40149155007a326475c19b908c9fe33fc40f090cd23460da48d84ff183c23fc48d65005a41e0da487b4c599662) (ReplayFast.packedGroup 6 0x7dc242848b0d420e941408025046507de23d81f68347068c14c8f89033a42320d1d14d1f56068c83541f78bb61b9c26490e303ee1efa1c9d6b52775053601885db0dce05340e187c70f7e57e4395904e8543011420e950f091629dc72584ae829b053401840098286002214cc19703323f3a04fc68d092d00c604b80312d6a027c0af82992dd20a842c381c68543027c0af82992dd2025c01896b503910a6604f815f0a4e14a404b80312d6a1bbc1f387990afa17e43dd87bd1a560b8c1c185950df249f42a1940d1ebe63a400f96c5052a0e5472190570d7e0eac1a28e652bee0b947ac82991da60df487a91cf06d6483214cc2a107260a6429b84d90a6e1064143819516b644a220cd047094a486a14cd1ed032a445a04fc7c7013d076625681d9260d07867a185c883831e6434286930f72193a04fc031012e0b8c04f927d003e150cb5a81c102c604ec0e441c199aa070204fc5f90dde00c404b82e30f320f9c3de85430832494c93e808b0756008cb78847f00420e0cb5a857d02f24c1c2488fbd0422206c59b835f013e06fc4e98a0103c20a641fb8bd11e3a113c155840b1e463c54794444fa442411c853887522490a661c183fd05ce0a620f0c6c70d962c0a04fc57d0062025c2fc82e324fa11fc37783e7260e1e643de85430832494c01196f11f7a2cdc01083830422022c0bc849110360d7c04f83ab0f765ad41fc83fb03660b8411b8a231df22a940f08e7d1d9107865ff84e507260a845ca81e10d2e61843a789ed1a72273c492441985c649f400f85432d6a0fd466a81be87cf180cb1642a583420a921bbc19503523e7a14dd2771cca0d72018c3e70dde00c4a068edd11661bbc018940d1dba0b8c6f540318f8e1bbc17198cf092a1bbc04b80312a564d3417198cf0706104423580052a721654a8d816502b222bc1f9837705365ef439d903906b90dde235951b0dde0b8cc678097006254ac9a683830b2a059445783f3100a056409e8411000a147c22787630f321eec5088e9d1cca10647cc8e2106ee262a20ccef920663c12206c1a1033e3f8207dc0fb033e066c7c4429b8ec61e643df829b081900c601883e78a4e12543018ed083b357d44f440318dde1f1c17198cf03b200c21d7c7bb2ac500c604b87c7187e00c413586ef05c6633c1c1849518b211aca07842909ba529410b83af1dce2ec406c81e1039e3f1c7b99082875f461c3f28bb080631bbc3e382e3319e00c40ecc159188100c661f83ef075e1bbc3e382e3319e0fcc04b8ee109ba1bbc17198cf100a0e0c2be952b089e3b4c9a682171f3200c480281cf104e20ac0ec841913490ebe04b87c307b630fc3e382e312f20ebc7f580970f8e1bbc4bc90e32a561f0c1ed838b187e0b8cc6783f307de1ea4bde82bb09ba20147c783e71112221c40b88251dca3ddc0eb4ee5a0ee458401c90c692f31bbc3e382e3319e25e4770d40d092a3b76a078429281525e661f87bb0dde1f1c17198cf012e1f0c1ed87992a5605e424a93a312f130fe37787c705c6633c61f951a9cfb40147f88bb09a73488490c8b9516ca47b490290a721de078406d814906d25a7a1d7c3af038a070c06281591e0131e671a950e98b30594620c595187f11ac24a48af915e4a7a574ca3b15d2353a508ca1120b9307eaf78e251db92ec661f8ac2915f2ec41ab487994ee4a7a3acd5f903851a5e3b5876d0ed232c2343d2771cca0d6219cd00706720cd48c84607abde00aa004c36b0011165e01f8e7c881b1ba437397bc83231d6424a418590f206140c897af20bd0e0e03b9528854b067c0c48fa2852b0e541a49056812f1f1c04b41f7a4921eaa08ec25901c1025e04b86e7054a07dc0af811d0b2907de0fb82a5012e0a543bd87ab091a492414bc47b2ee90a5604b82a52d5507de1528097029a1b9c3cc81f70a52057cb748595319a1a2c34b82952ee2390c39d81c328563b9214ac097054a07dc0af96e9029a0f4c94881c283ef0a9404b814d0dce1e64377857d02f211ec36192ef2abe633424d86a10b2a1044214841d04ea09c4039805f027a05940ac866f005650040fb986d04d6070c50097b102160ff43b2929f052a272457082ab070507debb9924908221b9c14187991ff20a5cb558765081a07dc71080d7039e209c9a781d9014a3e4a206ce2b20661f0c2cb89c9081a3daa2cbc40d2302431c2a58cb488172b0c59983b715d90aae5a68af5076e2b2a152c5db012d0a7623d972e84270afc1619014829b1b9c30385db2a36047623d98cc81f740a483540978f32053415285f90f76025c35e8213023a34e437c859508d603ea109c75f0c2e149c7218638823b0a9404b86ef029a17e43de87bb269a1af430b879905f655941fd875f08e61be4a95805f02b206fc83482b9288e57bc2054097854a17e4377814d05c6633c3de87bb0f323ef408e85290a42149c0af8d2b0b2a2cdc0318077012e084c091829d07fa06d4a3d9041046e5cb41554393a256065491042ab815228ec0a5429d869e0d141ca86870d320ac2109c1271e5e007ca8b814a812f0a942fc86ef05f60fec08e815f0a4e0b8cc6780970426048c14e81bf1ec6125214ec15f0275084e0939603003e03140df409782be1bbc17198cf252203fca138181012e02243c5411d854a17e40a6811d04265034a8d83930b29084e08e81790dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d6638286a09e9b1abc7a64f5788e611bc38946518db6197c3284f538d5e21727a6c2630fc53d2e6d2987b1b513d160518cce9de3220c778430f808a012c265430986120c3c03c4f3d92262b7a799cd01182e244c65f4f2f8dba5d942644f29aa3e1c4a791c44114d53c7616188fe9c0749647014f1b9a020f7c65f4f15ad6a06fa788c80129ba277a653c6c7194d3c3e35387b49e17129c251901c80730fcc01c4f05980a2ff273fc4571cfd3c0653f96b29dfb2c2c5838ae701462b4a77cc40108aa10e2773c61116d93b96412882710264d3cb67812c9dc303e4b224edd8e9a140a769c55930f2154a760c3cb0a8509b63a2826c9c73032c0e846418ed21902206d4410819202e0be880a9c6b1aac7854b8398922e0a703c0cf1c0d25863548960921300f44844435847e10d211ec23d29c10b5e04882d6893b04fc24e4e21848e3d125d9c3d31e652a9623e97dc94d71b7453548778d9a55ea402c26f318d1ca62eb95608cdf1d3c39445618da221da0bac75102e9155e3bf8bb285fb204c487403987de00e2150d8430a8502760e39747020a00aa01cc09d00721bbc15083f505fa1f3c37486e72cb20eb2150c09d07ea00e40c8c3d72d6a0eb204ec191013a149c24a4191813a00e437781910a4e120c17e41918dde1afc293819101da158204ec09d00720a8437785d50f9e1e94bb3452595322a240518a86813b0fd401c82a12a3e1bbc04e82fd8f9e073e3be97a4813b1bbc28a80390542396c24a85252a720eb440286971e1a162c29c87a50eba0f5c3e184991d7211fc33782fd0ab2155c2ad821509ba2a94710809d039d0a8637782a11c69158607183ac8543175c0bc851507ea0eb406180c10baa070c2b08bd10f9e0f341eb85350f2e0a8271ac6ef18f20d1c1d64c7988de2e56076850492571dcc55c43ad837e156c0e241e18e9a630205bc0cd016e4dd417841c18c9a229a01cc6ef038206ec01c877d2f621efc73383472a3d00e60e086ef17a21f3c3d283cd07ae0f542c6929102f21bbc3e78797011e06dc0d681bb0302009415c877f0aba0784b5a803901860a047dd84af100a22247878f4b1eee2ee201cc4dd0dde0d1c40288891e1e2a9475c83ad00710d1e07198ce83830fd437781c102be4a443b183490a2a057c4578b950bb23bf20e0c347270231e40bc88af068e1bbc495873317a217640e087be925705e445785150dde14d4495950b1e36543a495c179068e03c428a88af0dde38e4495903d0f9d24ae4958e349c73145449585d90f9e38d63cb83d51c7531e62eb84ca915f15642b081c6868f1bbc28a8179068e175c2ea81c717a21f3c082856112561e5c1ea8e38868f31e4377846f2a4a071c2b083470e5a1ccc45787bf17a10d1e63c81c70ac21bbca8c85151cb6523c23795250a2a05e41a3892b8f3651ba1a3c6ef1d821f3c3cc8a0f1c6a0d1c444837d23623fb49069175125642ba710c0fb1c413b063cb875d1c7531e63778515319e01740bc85d90ab22f443e785351d821e5c3ae8c789d933dc40d28ff69d831e6c1d18c9b0aa5301660285bf0b722fea602cc1d0b6e3012756c8251d593ae675c8ec1161616e457e4ec18b6e16fc5944eb9966a2bfc2e28b1c9d3b0b047e44e8d9b6216ac6c24e7d8946129c8004e77809600ac51784090a69396e3af956c99c73d34898824522950b5e16b929a8cdf19bc332806f049e554c0624a15942a396c69183dd19c5396e50a8c3a8073484485e803921f1392e2d089969bdf0a9c942806f04212bee6f78afb15fa171c5864def96362ca42e08b0a94534b5c9648a2885fb463462c8def1eee0bf2721d5a12d693876342868d05b937be6f780d901ae47da6f7d15701b646126f5c147022d27b659986a713d934e62d6859897232e440c4819f1f4d2e4688181931f6d0bf685e82fd01ee44ba17ed0bd2d16463217cc2fd05f201e227dc4fb166a2e4458d44fb9cb62e4427d4cd599aa06540d0910299ab45a40c491228f732b5c0518aea83ef33543dc81f7032a417a66ac7b903ee41ba62ccc592206063c83a4c598312066c8324c41a4ca50842bc440da68a08e4191835887cf10341f34c3f81fe5784190818097ff53fc1354bd18f461f3a5d8ceb903123a325cac7cf07aa4a445b8d603037d1a5e34b8b711f3e069482f4b718326063c7c24b5b8ee22702552d2a91e95288e53b83db31723872508d5730de9280635286a9117127b659a8aab16662bb44728ac293a738946cf81268a3f063c28f49cf804207ac94049a59a52169c7608af693174994a1083aa92f303fc0c048eda2b2067c7ec460581da1814c674639840618e2459cd11076a31fa457c68f2a1e120a444d03316e241da327c64f1e210ce619c900690eb3a14350480b82fe0c9c01547b9834e07dc0c790fc86730ce4845833320f11a5e0cd8189033e3e0a327c0d71ced147e0d281a71f45125e36182b489071a14c39444f9e3a202a1c0d0931f8a476c1c091ee88330cdc1c043e79f6606a48b24395abf206fa14cc06300be16520fbc19b03420624831414d93b2415a04bc0f511d900c6a109512803300c437385db029a3fac3e38def070600640af80ff0b2a4a4464498cd09061a7ca0d81808033053404b80311fd6176c37387bf0e6e1ce439587c70dde438c3cc8e150f56546c2ca8019038e05940618f9707fa) (q (ReplayFast.packedGroup 6 0x3bee77d834b055d38a639787450e8638a24c0cc730afe317a331c07500da1412330c6630cc201e23f9c0811db50a2e14587f31301389e34586930e25335635a8f2894cf11b47204a058bde44b23dbd1eb208a0b048e344b78d1a1a5438940a586d227fa035c17b24a6389c0358fcd0f9d01ae713806b014a12dc66a93cb166a33545878b1d261a0e4436b8ad907c61dc43db893d0a12299c3ac95211cb627645958a0515852d860bf89ed945e50e401544b79c4e05fc25b893b083a1f3c1d3942b1ec122ce4f688b316c13ad61399714939b0c2c4e64eab8eaa3a8636b95a4901b1e6c17d93e907fa0abc40687f71d564b9a5c4cb891669397e9ad81d6981330246134e27814a342a4bcc08912f1378e8b4819f1fc92e2658785c715fd2dae49f88dd12821fec4e8874730cd01ae929806a8f3f1d3c36497f92b1a25041ba88df0f3e0ff24b6d35b297122ce4f683c3078a2daa44bc8970817102c1e283bd1711102e5da83b91a210e7620588b30107102c1de83c3189901ae052806b073a378c71389a512da07dcafc8e531772020c2d58cfb174a361c65c83bd3089378e2ee8a4d083a307c685ce1316610e764d293cb0bba16cc93298531bc62ee41ce957d1a16020c2d58cfb1b0e30441de8f0e8107362c6b58d11199e05bc0414d0b96662c3c5768ad9165e2c7459585090ee20c74685860f0ea64fea4d2cfab1b790e764d2839d0b5633ec6c38cb918222284635439d9b1634440b7839c9c273dec7a28fab0b5633ec0518cb89bc713b45268b3126d610447bd8f451a1216ac71a83bd19f51af67d7819321f918e635e863892db2ccc59a8a9115da2cbc7508ad880d701ac4b687ce9bb73dec59848979666225c548496daf6e1772400c34f07f913fe1de87b4873b2ccc6888c7f1b7a30941da839c84db1dac6b6406b814a02242ee81b909fe06ec479826d00d604347129853177214c4400876312da102a5b0cac307822a424f6cbb516660efc63f49a593da2cba4b6c1a7306920068b190e7213e25b4b7644c1828a1302018c0e900611fc654c857f1519029692980a489830544860435ba00a4554810915f218a00248a3428d851a46a45b091e8814b029426095f906b614ba260c4c1014a070a260c0a50bba06fc25c80bd018213040a5835b883a307c7a5835b1bb50bce7898e5f0be217b481082c1228d029605281b913260bcc7dd81b72bf209ac27d89931fe63da429780c900fa537c4008469093e1fc49ac80b105864064259c7112c210bce08280892e9a06042468273090e1e6caf781b72dd6544c1d38f59013a01d43a395250966378a052c2f3132602944d287090f9d26969468ff10f9d1fe649d948489ff03fc044826c85e7029407f85dd04da02247f4426d830257bc25b893b15d210741d38e131ebd029613689930a5e123413584fb014a1c443e740a59f76264c297848d1fe63ad4135848b090a107427f903320320a2c06980a50ff2218c1798985038d0bce37786fd05e6511c15d84b71349408e37787ce84db1774136806b1fd35edc3e7406b8a5e10a420e808929fe150c1fe806f00da12dcb258181042201ac1c444b7abde3894015426d8a5e177423d849f0376614c136878b04d612dc7f492ef134909b62468fc30bba614c3e7826d1e96269280cd1fb0bde455a7b4d0230bde415275acf690bde3ad27f4cfe90bde4064a6f8fb09fd34124a6f8fe8a06713b43e74ff39f6e17bc7f9502984ee1bac170501d8e7214b280bcaf7159a0ecc54d500d95e62d247fec3bb152d3eee7fe8fba937326e458b4fd595120f7c5434f139e263f548a950078d4e1aa454d4fe196a2268c54e4e5f9cbe3c4c2f791d10582414a7eac5ed22a9313e6278ac916920edc5794fc39fc217b42f7916e9d133a248c385ed23150a367e18fd5051a465a7e1c28b050e3f0a802d00501ae032c81a5005a2aa03348104ffd8bc217948b84ff98cce1f3a315c2790c553fdea6c95f29fe30e1c1c284f89fc711a4231840e83ff07fc1ac4fe1a44e17c48b842df845e0b7a5b1c3c516c53e1e1dd8524985b0eec1e08aba98532bdc7c38b4c97c330b45f08bf1014630a27ecc7672aee1e127ebcd211872089c6704fd38d925fdc2d24fc5833e458a7ddd1730bde48b24c9cfd7132513fe7e28fba89f313fc27c80789f7b3ef42f785f1243909c6138802a93273f4c4c991889faf17842f285e323053f4e2f785f1247909b62ee86b704da50aa7e6c79b0b6627bcbe4973c9f9316ccb9e89ee9f8f11dc9f298469f8b17842f291669f7b459c2f691649f7745a42f792228613048c092802b0612507a7d9c60f0d4a24a27d5cd8d0b562cd27d4d85712593e9eb058d129e8b3d146884f598dfa3d627d1c6990e8a326c2bc4f4b8b5216b47a54f9f987a4d446924f99856e2ba24b2c965168d3e5e715854318b103c627f80f086b70d6c7c38c9f0b4e3e3234dc69b2d1d2596579896515bd3e4e0548ae89f1b1ee45924f8981462b5a684cdad1a12028c6634f87b0a22d427c2c5ad0b5236827a2cf451b7936de6db8d0d0146332a7bdcb351eeb2b640518aec9d3b3a7415f82c31ee93a7674e8f7a9ee73dcc15f82c320193dce80882c1221937f66fe908705823ff27b8d3a70b56360a7b5cccf06f231fa7b2c6bb2e7d3d8635a869f04fe3d7c24d84ff24f93d7624c86fd0d41) (ReplayFast.packedGroup 6 0xc6c1498f4d15210a4e1368b35161e2ccc5618aed0636020c0b487550ee20a4c555985317122bfc58e850908ee2c442d24293966a2d6c587426d84da570c14989a48d5b1084299450784f21b7c18293d117cd0a4e67d87c90526141c13646299ad6362c6dc8d488a0f1d8c0a683c92bde367c712817f0a0e29744f6461b8a2e50e2283c5ab148a27b204fc41d013d134653784cd28da57bc2688a3a852733ec3e48e2f04da33ec39386b5052609e426686df0c560c1430d93d1259e141c16e80bf005627bc10c95f52ede14dc3d38e8c85271dc41368cfb0e4e1edc35a88b31f9232bc52e8c7f184a362c7d186d704c2142429f8941127a1fec42692e519e262e46898dab0c1e07d43568629138a0a4c2088d4901364d7a689c4291a2533c66c58a5d1f921e6c0a681690b4a11dc6a493432e7a0e940d7806a995f1abc2d58c6b1d5630423dbccf117691c9e1368cfb0f36053413986b7290a49944ea830d07961d140bf82b5268627bc2ee87270dbe4f442834727a68a59643938caf0b56297449d47278f6e1c9a689c75f2e7d34260678eca99f71f3cae1826c99e316ac5d247278e4e3092657cd8b078631aa2b0c4330ac109b6685826d1a263e9c6574cd183121692657d80d166233c467d85090f225fe449f886724a61d741d883ef07ea31343a88c971c8a26dc1bc98b11d3509b6709826c8d030c6c3a88b1084db2cc41368d0b029a1a046b68f291b1a1424657875d190132be3ca83b506361d4492983d7176e098c1cf887d10ce20e46d68429095a62942974b118f2a2c42340cb311a16028c6db8cb9195e1b240b785c30a1214fc49e92e510f653ac2d28b7b0eba1a041dc942f1889326e6af8d85123634da604c16f1b71284e39b8e2892ef05bc65c47a78866284a3c6d3a70f421abc45c47278b563042359c6a70e9a1b24c6095a5126a24cc47a88dd121615043c1469b8eaa5f521e8c6f105ce1354bf7414d87a2053400c86718f8a2cba033c6e900cd0f461e887c3029918860e181c52bf240b2046d27d0062124435a808d092514866c585c11a910f460a680190f8a3c4a0a6c14d0f920f420a6c14d16622ccc3a68b3504da0f442be8b1d0a425edc57f95bd2f351486598814d0a423c3c1e88f7b24ca1882333c47727c914860b48b31029a2ccc3a68b0f166a09b42be8b1d30ae24743c1414d87a2053429086b30ccd14860a6867107a23c3c29081850f1a149c9af4521829a19c4171898b1a1505361f9814c898f06fc25c81c2829b19c41e882991e1e1a6c3938fa30792188434b84c70a5214840a6868d293d1c9e70983d08c430b8cb5a927d011a0a641c181bf038a05641f885dd09f21882136c76704d91be60cd90a88ce30f443e4872705c61be42a182991e1e19c40be817f2bde00ac517826b2bc2057ca0d85950d3e4efa393c3d10f9219c41e495e1074a0a6464d879b05c61be41e88f0f268619e237cc3d107063c3c186869b0f9219c4a1387268d370f5c1e58d0a898f1a5cb108ed10a4e057cb0186f9037e070c25b869b098e17723c6c5dd204119c617186710a863c3c3c6904d04d51e3617186710a860f4478783f30d6a3024bdb86798bba27bc7cb467187a20c3435b816916623c3c338867901121e346048e5b12ee5c841ce87a71b7a344c6408c271b5a1d3418d82670d561f8a604ced10a4e057c80c849292ef1d8c14c8e150a6a165420e816510f11e9e598876707a20c34787857d0f4e55f47a28d090e9a4e9c49988dd28591e9e1e883831e1e0c34393d71f07f919e635b826b0fee057c7ab85948ce30f445988f0f07a6578433c878d0ce2396c6b68dbd1a2632046d6876b0e9a183c3558e6f0a12363233cd7b70bba3342338c3b107a657840b48b311e1e02243c68e5b030204147f487670f4e3d143b3874d1f6e3dc43d7892d0cf619c433c88c90fc61c9c18d85a518d51e9e2d989ef12ee5f9c4e08c0887a31f3c92983cd16623dec3e78e5307a20f343d343d19e1e0b8c3e78e5307a2150c1e683cf2bc209aa729d04920aa1f3c3cb8f0f24a61afc3ae83d720b2394c34b505985c65ad493e81bf02b2580c2ca817908de11acba896c49ca7057c2ee87970f4a0f5c1ea81272c065884012801f1ca606fc14084c6a0ab1f3c7879053a4a61d741eb904f83860714b0196b50d2d4126b2587cf05c60e0c78792530eba0f5caf0820f0a8612b4a478888a08b49946cf88b2a0831de418e9360829b1e6c0a64e0387c2380c48a503d8e76558a7dbc93d0b561f747db50358b5631aa819c22d2aa53ede9d38d829c5f357c2d58d6a9c3f387c9014199833238ba668c9ef1c5506666688fb703323e42816d6b5030940864f78b909fe740b40e24dfda4163fcc87941979bfa065c74e50198df2389a802d045240643b48f58009238d3fce1b591cc9e1f5b8c7874ff1a096482c8f890f3239a002606680089f570b0c16491b89e1f3c3c3e28f0f1fe23eac0be817f02c60fec1fa86f91c4e57bca8d829908ca11ac6a74fab82c60fec1fa86f91f553fc67878e1396621f247094f0f9e1e3f327f4cf611a213c3e00c8f0e9fcb030c5dc4fcd87ea3b1a7d7d11d213e062c7ef4fab896e0eaa7b4c3bd1ec316ac67d4e219c42468c12191de9e5336340b78d129e27361c2d58db49e1f2cbc6c385ab0f8636d277fc24d1dfe0e2204cc27f0131))) (q (ReplayFast.packedGroup 6 0xcee19d8681110316ac6834681867620c43938779063a1d341de98c10b561e3c499850b11ba24d446f86a703be294452a8d430d96336c3c186f10f0a0b9c2be85830b02136c1ba837b280a0ff471a94ab1b290cee0ef833b073616ac68086c90d4e16ac0ef98870b8e0b2c1d883c50f3e2e1cabe8cfc873716ac681433b81460c741de83df168e574449e887b073605a40c78189032641c48b18fb12bf20f4c78a40838cfe1de4041833b1aba34946498dd9323236a4284816f0b821a04604433b83aa33ac6288d210daa171c3a883791fb10756051831d07be07546d240838cfe020c5c1888118a6347c69183c30eaa0de4c60893310ce237419d971b03e612b468c48818cfe020c4188727077a16ac3a698c112662374428d70b18ed20c62d58da6810720c42d5808325ba24f43ee8d0113ce312a041c5ab010520c63bc80a3063a0ef475483df0b565aa4496957518e51e9e6478c39076a380a33fc67f19ca1e9c64e47ef8d862672198c8dd0ea21a9419888388f4f32a496e85c7127a4b946048cc28cff19fc33847278b56368a33fc67f0b56325233fc67f0d3716ac65f467f877a1a9c36485ab1946171c1658cc08ce316ac6624629982e2fec60c86a70d92171c16543658daa074e2e395a4829b0f0c1de8c4a810731546a18ce707861a6a009c0830f86020c3e28083002605ac587814d15da2cc4599874d163a14243c997a7165a561439d8ad9165e52145488365289a2aacbaf81d306c621420a6c7c30ce22cccbd38b2d0d8e1a9c56c831d0f2a176c598874d0a7a241cbc486f105ce1354bf78aab163a14240e9401382d6004c0418b0f0f8a1f0c5978aff163a170423b8509166618a45968b3112361d3447892e50fba0532314cb2f16662bfc58e85c108ee14244ba86190ef62cc43b5874d03c62b0c56c837929962334499814d8b4a63040b490448027020c3e280830f8605ac009814d161d0e7648d8a9f098905365978b330d4e2cb457f86cb15da25cc4b88b310e9a246c78b88f1259623d42c185810fba241c49287a106aa1bcc378977f07620e7444b83bb05ce036c12386c32afa4fb4b4f941f0cca0aec1ee821f0472473a009c0830f8605ac57f8b3301062c7459786a708ee2c3c284877b0d962bb43ca897312ea25c40a68b310e9a1dac3938aab0c522b6418e867f1522225c131901f2ade1f8c59586130c2a05c40b994ab0852004c792889b082d19fe1e986c305f626ac993941f017602fc1168a2f128d18a65978b330d4e2c3c2848aed158618a433f8e6e8e4f2c3c3b58b330e9a2cbc3538aff08ee14243658aed0f2a099c314872707a655f4595860f2fae1fbc34183171c451c9e59986cb1522225c26b462996662cbc5768aff12ea2b0c1ce835506363a8c4998b2b10ce26840ec84ad0852198ca8c8de10a5d0a4eba5978884db50e44d9416b82d61f0c041416d82d2367a0b5c0830f8a3c4c598816b02da09b46d88293284e2ed4667944d184a1486bfd974b12c10a4e59886111b161e4c6b5850918fe26fc667426d82da2cc4041816b04da561439d948505260d9604195850d4e2cc43a6878f029a22cc3d08935126623d443388dd0c52148463d8c610d8e5e1cbbf83650a7918a646f88f519922decbc38961043220845ef452196620c641bc833d02225482136c26d206a509c149d44d0b560a4c5d28c11078a135e1748cda84db2d6c4f3416d9662020c0b586190ef66344bd381e302da31fc6678f6b04da14840b4819524ca62e45da87211b56102e35d8d1284db617c46641e3a83629a44ec416da06a279c49988dd0b5629ba0b5c62904da020c0b58d6b1a2236d46c5850902de2cc43b58ccf063a05b420581e3184a614c9fb85211b562344307874f1061078e47e887f110223d446897fb0a425e9c6d8416d9ad62cc43b58d8b02de36d40b68c2503c6176cbd380c330a636c45da86c704c623a443f932131a5078e18e8d6b0ed6362c0b785091a9214843658477119e234c58888830e9e1c946d593f7176905b65988db5122637a44408db111a2438c2ed852082d7020c3d382bb1ed23c4c1368f610d4e2cc43a687a1126605acbd385ab1abe36147578cb882d71a9c598874d0f4224b449989350b5649b446e88df0ff6357c51f8a43197234dc3b5831d0d961bcc37887830f0a036c12384d70b064fb43ed826311d20e640b6816b06ce142c3e8940503c65bec0f987268a17184c285936096b724d447a8b5a8f4f3da47b08f1316621d3435387a1125a49b43d34b5b8b56326a43bd74b0de11ede43b887e8c53020c598839d0f6e2d6c6b58d1118fe362ca62850926ce1d440b78b110a42176cbd897a730a611ec39589b31b622ed4a218e471b551486290862896b72cc478985ab073a1d34c60893311ba31ac537d70b19711ede5988a6f0f6e3c4a537cd1118fe30946678e8312251ede3a698c1125a49b47b087a78b5630444898cb88e4f12b46c145218a4235aa149c6cd0d8e3082136c78f0f2a3442041c0832b860a4a041c26d01060a4c0a689750ec60f246cf95ef1c4a2d82041c26d16662cd4587877112ea2b0c3aa8083052641149328a910d5e13ecc568b2f17ce3a84555429384da376a041c26d16662b0c59a8b0f02d22c740418a911f524972041c26d010605fc0a689750ff1020e0b4826d16662b0c3aa8aed0106) (q (ReplayFast.packedGroup 6 0x35545e285c308ee4b7449f893d10ce4b942d281693172102c6e184df19b90cc69e585ab0a12077c1988c931aba2f346ec875108ee17042fe8869119e1694668818f02d2064c3908c3d29360c5ca508ce48e430ba44248e9507e63a7a2fecbcd1926213447a891b1ba20d0461e827919ca0de43908dc90d76344caf783f32aa90d06334890103e612b46e443318a12077c2e186c90ee25fd44a0893f127a1fec42688df10ce4b944b884770b4a063c0b481933172608c44085fd12e60cc43a78291133a1334a4d8a3b062e0cf49838c84867b1d4419e834106f207cc2568cd2933b102c615433196e60cc420588b892e72f24647829118721334a4d8a3b062e4c1c41c8dc692e323746ac8c5b2e1632a2466c8cd11a62eb41df8c7491a70f141e18b68919b233462f8d671aca358c7df893311ba5c2c65648cd86ca23346d48da718ee3efc49988dd2e163312466c8cd0b8e4b7449f893d11ba1f744698da518ea5c2c66148d38d921a9c4f382cb18e5233636487711a8234fc62a8b930d5e0b2c3a68fbf0b6624d449988df11ba5e62465cd41078a2e4a440c1c32c06316242cc1891f41203663383bf1741202e37282e086cb2d1c5d48da11b4634f43b5874d0d5e0d9201bc7cd03be09cca1383cb24ca521471295ef0e661d143568037101a0bec35c83fd2dbe0114361825325ce202c4be8389083e1b946a24037a84e0f2ca42873324ca05fcaf78e25006e17e4981962513d91ab61858dd2806f52143a387450e660f2caf78e2524ca509c0ef9747101625f401b9659038e57e47f58530806f1d1c39987f7006e0c1c74794fd2bf23fac356485586ea4e923a7c6a90e9e624c7d942918d520ba413082908f6b24f40ca88ca8e4b098c1338b5c86c707cc5b24227814632fa090c6cb1b4e35fc5e5816f08ee04841b1408380261f2c041414d8ece1dcc65a408380261f1c0a682270026020c6928cf70ba2077c6908d050b861f3468e84eb26e2345c305857d2961089e00987c7044d0b7e13b82de844f004c041814d044d1a6e9a58f9e8cb70ed41dc8b72844f5d4c11344498b8632da113c44926e213ac2e881df0c161f342be865b02de1a6c1138ce5300e3742113c3e1044e3f5c66e885919a51a6e61e8c0f187230ac61a86718b8652c232dcda9183636946c98da107c22162224c5d109d611ec371975d13ca03040a584110ba213ac9b881df0c161f342be844902de19c432d84a28ce336046ec8dc91bae1dac4e4465b9fae089ca628cdd1392334a224cda530ee36a20a6c0130f8e053219dc74d0f05053632d814d0026020c4409753067619c20a6c14d12e221541de97d50d3505360098083089225cc39287b50b560f140a69853170d05361d886a70b5632540a68d0317da1d8c97b8b6b11991ed636488d3125a491429f8c9525ee5d4c5f6444988921a9c1de87b5093e26744968ea919422f6a224c3bd0ee216ac4d087550e9a31cc66083df089126862d58771077a5f04ba98d4a933b1a9c1de87b52ea6513a4b9c7670ee233d24b8c5ab1a01234e9d385ab119b4dc467e48978d8e5e1c31e821908561d2a3bcc771182a1acc60c47618ece2df2340c4d51f81196e3e680128107004c3e6808289b712b420282030fdd128e5f280a3187110c63b397c4873b05a405781290391020e00987c701060e742188d7b1b0233e451c8a3d1a6a35dc81383bd1afe10be353874d0ed2630466d8935126623d446f88dd2f0e18f4378977f0f0608fc21784db02a21faa218c39d0cb60e74041872508621d841de86270d9e16ac2518d648c4f16ac69344a38d4e1d34c60892d248a4c8c49a88df11ea1dbc31e84a3080d10c62d58d60873b020c313839d1ba235746928da906c6233c47a891a873b189c041872711020ef4218991b0d4e16ac1ce8da688631a9c813878f1aa628d45198d5b0eea1d3466d87a1126a24cc47a88df11ba14f4bc3863d0de25dfc3c1831b063a090421880db0b065a7a313c6810c4e3474c378b468c4f1a04041862719d634b4578462781061a0499c86271a5a366c6e7836324d25fe2156c31b05591a0604186810b5634f46968d968d03409c3bc8af11a5a1a023bcc6a7077a16ac3bc85c7059634b46cc47798ee234fc3598d3a8d0316ac673408381061a046c085ab1ad11a06340865a8ec316ac6b146818d021c962d58cee8d0316ac6b2867f814632b232dccf7196e028c6be40838106004a313d8751ab1112635386c90a061ec43a9874d175655f46c843638b82302219dc8310e9a0ef419d98c10e4d0cee1de892d0b5649b44898c1c850b31d45be8c1a83ab0ef435392d70f6a24f43ee944e810719fc041833b03aa34946ec8d5d1bae1b2c3bc81df1b5205bc23b85c11812233c46688d311ba220c47e8725187a2f3417d83d327ee0ff46e48375137507563bc81df03aa33ac68e8d210daa171c3d78941127a237c9728d050a1211dc66885a5032a1a041b18929050a097c3a78d172afa10a45c78261080e1d845fb84d505ce1b94c72849486c71aa43528b8f2afa345a142c7910ef2142467586d50b8e1ebc49e891108ee24fc46e894111be287c49482851a2e55f49a684ad080a2e3c32d82050a2e09842038785089228bc5fb84d506c602fc9db42859282237c3fd876316d6189c3b083d3050a2e3a340c60f1d623a7c68b85f92955) (ReplayFast.packedGroup 6 0x237c3cf480d86621ed62d685a91b491e9e1de8b628e3b1d84198871d101a0cc42d48da724a60fcc70d8baf0ea24adc49287fb11be4cb44b08d95183a102c06190288ec31ed43e488230f6a1b741989853263a20e43b087790b7a1dc43d38751256e247492287af0dae34e23d3c5bd0ee21e9c2d38d0316fa306241ccfa325dd128e2518bf690471ed43e4871c8ec31d84410c5a918bd1d862d48cef180e1d846b247b5a9d61ed240fc5a91ad120362d48c768f4f1e9c69047b590460cc2097c5df025d1e7e95f936a8ef316b43a7c5a918e90a7621484ad054e0a7205bc2c1016d196e1da865b18a10ed61df83b507862e3a142c2851a091c863a789a307862dd238ec67d06611b3e60e8d9d043e331233ec5ad0b5236a2333c5091fa5188631085c50b8634ba310cd3d0b8e358a29fc02108150d061a0819f10b10d061a090fa89af452c0cd908a881f55440cd819f1f150d060c98fac8663004c147c7cb029908be0e196030d2d053600987c7017b004c0418037029a17440ef974707923894a0d827f04fa00ac34f86990d2a0c84a42944d317a02f43c081e2817b5d1c22186570caa134c2648739017a50a4207951507fa0e1c98c41a3ad6a4ef20a6c0370106004c147814c83332ef4941414d8f9a08bc1a093cb03be17440d1814d188e2f5c7438c86829b17440ef81a3029a0664932948502d20c5c1988c0f1836135c61a43318a7e2d1c66e8d791b42372c3a88509066114fe0a6844909ae35f465b87270e3a35d226bc5090b865fd449f893d10724b942d2867d26c21d449b88dc6889336946618d9b0ea260720d1c7210332319c6458bd718ea2dcc2fe97f4833305340cc8c0f17ca306c61a8c390a12170cbfa83190ea224fc49e936125ca19f46688eb0833306645a38cdd1af236841f192f70a12170c26b41998cce1b3c1df82e90346112439385c30a7e0fcc7358e250c42049ca7f81988e4f35f41bc8cb68a7f0ba41df86d70b8614fc8ab8941109a067c14844498e4e0fcc901844923f91c9e8ec91dd08930f8c22446cf8dae2e845e48b810a12170c29f83e309af3d2426b46679b4a330c5d6837907c60efc17481a323fa0fcc8ec43419b524f2c0ef85d10f9a0d04117c22f06010d066498dd919ca0de46eb87511b02142461e975f1ba21c843a78bcd05d2068c1a08f0707e63baa1a0c9b710960d020d1c3f707de610c05c862127d6150c0d144d7936e24fa198c21f07c61b3c30883190ee2135c48896d310d6152c1b9414d8ee20532147c037066216ac00987cd01060c04393828f17a6310c7438c6e851f0f0c1478c170ef2301a147c7550786207c3cf8667051e1acc4d78cac851f0a3c65f948507960f8c10f92d12389199e5a3866719811e7e6cb8cbd0ccf0f8cbe04301a59e20841f983010ccd1c9e04185ab0f1e35a46d18da71b3a31dc60e874d0d8e0f0c4f38cdb12660ba429e8baf062e5212333d24727d10cc6009803701060cc43e6822f0e4250fc14745038e9a1e842d586af17510a3e5a3874d051e35ec6058cb3173a05341f19830851f1d3439385ab182e2ea465f83e30dae1abc14743318d4e004c01b8083045e1c8433385030f3e1d343d0892d248a16ac6b48331180d1e7e6bf8c0d18ca279c4969245303d08be2e881df2e8e133406188212e8208bc0bf809d08863cb2333c013006e020c39086670b561d3435388d30f4224cc46e879f17ba5c2c5e9479f8d4e1d3446987a1125a491449988dd0f3e4bdc428479f8d4e1d3446987a1126a21346218b79109e0a4465d809b0d765da2333c5ab0ccd1c86371861925dd199e3538da7183231cc36483c30eaa60bc14746298d965e4201bc0130f8e00da281c3c3078a2d9a26bc6d707c60c64a2a981286cb1abc92b4331a5ee32b2147c7710a0500de041801303be1f3401b833128360f24a268d9f04fe09f4712816906ca0a3c2d584d708ee18a46bc8b471bae14242e093e5144118a623b93cb0cce35f45d08d81181e1aa499c97f9128224f431492568ccf11dc28485c10b4a1c844678bcd0bf230f226bc4d71aa90a3ea0d827d04fe097ca2683c90ec616ac1478d79168e375c6aa85090b82199c510428fa796278426b8477051e35f45d08d81181e1aa499c97f9128224f44e28629a5ca6312147c4770a1217042d288cf11a22134beb89432fea2f345408c3d1b921aa4174828f005607ccaf244d793c234cc6ae8a311ab22e5c60185c330ae1aa4174879f12061bd46a884d517090d96a0d827d04fe51341e487cd06ca232c26b8bad1b5218a46d044d7878a2eac5d78ba91732269c35392dd0b8e00ac4a0879f11be22e420f8a2b1ebd0d96a0d827d04fe51341e487cd06ca135c5d68da91a8218a66b38c1b25ba17f64a085f991be25821b2c3651ac5135e3b189e10bfa18a42fc8b991aca135c60346299b4e2ebc26b8c1c8bf31a9c96e86290b8e2504165884d1756292414889ed013617e46f145fd9a7e2e4c26b8bfa8663004c04180370f9a077c4668331287e16ac2fe84770e9e20342e087208e9f324c1df8bcc8e4314243da97f48bfb316c1df8b968663004c04181df0f9a00dc46683310b5636046be8d7918ce2e8436493390ece1d4435497f9128224fc3fd88df11ba4cb46b784ad081657d4af798b912c25e641f98a25181d0cc63e685090b560cc45a38dd71916)))) (q (q (ReplayFast.packedGroup 6 0xadcbbc84e3027207ba15bd747011257bc71288cb290a4b6401581b72556111435c86ec854b06443478037056e1f3c1e682a52c064a4407f86630302175cc5142a58d1e0adc3e783cd2c961e8c3cb803703220a941f78341007258845a38ed310b10d0634782b70f9e1e8ca1d8036856f064401b85cf0c065d1c15b9603260a03fcc5181c70ae61cac3bf9331005612d443a42b7806e0644301943b006e1a3c0c882a507e60fbc3018aaf0b9e5d1c39587310aea04e41a083cb03020adc53d825511110d063e583db074a00dc3478191054a1cc4301872b1dbe1cbc396852f0812121424586a11de62222195cbe50b562f72152d74d07ae0f2cbbc84e302721f3c0f7c5cf0c0613ac27b85730cb6112a0c8c191120207ba0c8c3f3120206440f7422f854a0ddc35e41ef8d1e3b1a0c8c19112021a3c01b856503de2f44af0815f2c421f3c09387970202154c11741ef8aca580c1d8819112021a3c01b87cf07de1e5c3d187a507ae0f3428a8a130a5a22ec1a081bf315207bc3bf832b1d1253d42e4432b9662212c6db8e4506f2329c5bd8cb9194a325c66486a908ee05bc77341ef8a2a580cb1592af0aee4f5c5aa832b0c8e01b40f79555018922ee94880ff2c96017c45d45658322240434780370d2e15945e880392c421f3c5a383ef0f2e0f3428a88590ab238ea42ccf8f081e38ac42c945b19bd1596480868f006e28243e7419192021a3c76388cd12021a3c01b856503221f3a2b2c8cd006e24741eb96b5038a06fc2b2960325f92476480868f0f9d2336480868f0f9e233492948d187fa05944684911a51a0ff2466c9010d1e1f3c3cb80372a160f5c1e687a32d6a5de44bc88cd122205e42a94911806e1474347890125fa1f3a480c0370b9e162430545558aba1552468cd4d11011066861916d20e6457420c9138919f3c2c7ee48cd838e071409c977891975d1c0e398a32d6a0f2ca4295ef0e762982440c3ef3086262c2a182732dbd0c569f4942b0629213e53f82388f4f08e411b802100de031232dc57300961dfc42781c2876b196c1da87a68983053c2604875805200942258075024d1d86982877f2c52112c03a9290829b3e7470f85e70ec20532434c77f1e01219625a874e90b336dc2dc8f1a909f02244274851a68a4ae4966484fac96298409c818090972cc46408c450146313236ec6dd29092126030805f071120e677b907d06664262411d03f21ce00248e2480d858640aa0f4ce3d03d23d923f5c1e5139d1b7697397288d1f1f1401b85d5006e1a3c2ec97a930221f0c3e3952d0fd6203494886dd007220867c28f12901b00dc3be85d903860714b018e670d2d1fae01b85d92e8e5ea4c08952d0efa1fac94886dd04d6022473381c7270204e40c095ef15d11fae01b85d903861f7eb0181f68f83117c3f547878bd2179c8b2468f806e17543474779abde592a3a7c4630a091a3e01b87c707f60fd43a781ab0272580c01b952d0efa17643df8695075607743cc86dd18f21a3c34a951f2ea2543c5aa96db25011d86851833723511d3e1fa80370bb25ea4c08877d0f7e1a543a78e25074e049c39987471e9e14d23a7c1dd006e1df42ec952d2f521454b59857508ca112c01180c509c6072236ec5151c5a14ba33fd5f1206119e60768fe30a09062e8468fcf03164442339d56b04aa1aec43a43bf892214ba19ed203029b536c9004121a59619cc76c4037829a048440f803702421f0c92983cd0b5233bc33f8d68829b00dc3e5816a824300dc3e183bf006e0cf40a68b470cf2570c69194eb024119e619883bf006e05345a385a924a60ec41eb83cd1756340cc228cc0829b0cc41df857f0662177c0a685dd006e0cf42dd925307ae0f341fa86791326462433181890336281494890ba8cf31afc2ee82e320a6633c33c80ff2e9206021dfc7c9006d0cf601b87c3066216a40a68c55006e0cc40a687c9067a350c69f8d3d0ee21d4436e433d8afe34fa01bc0370e9d09b690f85f322d100de0a687790ec205341df826d006e16a46d287c51b421eb426c857f0ea216ec66183190f0e247c49388650fbe17d40cd81a106790efe0a683be8ec31d843a7c26d029a1d3c01b4761829a1d843bcc12f006d1d860a680370ec209b41df85a91b4a1d4496e893f11ba15fc3c385a919851d860a6867d006d168e1f08ef10b4511262319690877f33a401b426d829a16b401b414d877e1f0c1df814d0ef20efc2ed87c52f4e5aac3958739029a176c2d685a91b42112423d801904d9130e6908bc9168e30e46708e511b9d112660d84491b4111463a88786829b004c3e0814c877f1d8422884c30f920efa38ec7910dae098497543bf86622084198871d101a0efcae18823168e33d4c228cb4904716a433f8cee903f16a46b2480d8b522e6238ec81f0661130e198812f08a30cc43b0871d08a216f426185a916d231cc4c087c918e21b2468d94b10d5225044118c6c89871d8438e84510f920cc42d484c32b862032261c7c9168e130c68d480d844e1e7e3a8857f0ee21b76ade8d1a844f089c68044c39282237c3648bab30b21aa43cf8d9088a30cc47a587610e3a203419885df0f3616b42d48a4f175a3e8c41c8f850dba276c4e5973d2f6e13b435a93431a72130c22894212d8a5c1caf98a4b0c9a0b8c17948398afe16f43648d1b29621aa44a08d931047) (q (ReplayFast.packedGroup 6 0x6c38387110dfe0fec1f9822f04d64a4407f805f001e3c3424c95392fe6294c1d340ada0060da41b390ce814f006c1fd80370bae006c0c883f3060a0c34b2c94ff0fbe06fa037c64d31ed006e0c887c9015a029c0c8868f006e1f34078801b00de0a9c0be817f03160fd40d681ab2bde3ad431588692f6e08e40cb90050ec2059c09e878723ad065e0d481a70a3a3e420c5c0370322029c05680f1003601bc3e6868f081e38ac0b3d7b70a6e062c59889a50b8a32e41bc8c6a827b3c146028c110b8a309a037c3ef07f209aa00dc0a7011200dc0c880ad01e21f3429c851502f20a9c3cd817d02ce04f41fa83a3074a0f2cba396b503465d3493e8e5b038e18ac29b829f00de0fc4b21821715d2543c0f8801b046e18ec0cb840108aa5abc21c4197832e066c85a8e7d2165065e467917e82cf02241f783f910920a8446887f8827b05f428a80892bde0ff40d58587290a1ccc39d8e770af503c6b0195992bc2163c28a857306ee15d4296877f2f6e191a056c0a7035e06ec0dc80370bae173c2d981910d1e0a143cd817d0c5602b41d883ef074a04f41c0864f081e3e3c07d82470a6e14540bc86b501e2396c7ae84a30d260afc16193c1032e01240b38851147601e4720822b0e26229c2428419089f067c0cd8f6e82cf16340b34197832e40521c0c13d050a029c05683cb074a0e8c1f783b1032206ec315817f02fa1e6c0d781b9006e175c2e785b30dde1a3cba6927d00de5e7c29b85151cb6085c14f85591bfe543c251838119c6066c51384d7048a41e21c0c44f09ba0e0420c819b200226b47ff441989ba10644d6901a870313942cb844f09ba0e0416186f90921128e69c8b31184a309c7db8a2089234edc8bb85648703137435e8381094a42440cd9150853f1454297952109223b7c36d8646827b0a1405380ad07960e941f7879b032206bc0dd86ef252257842c78a1300e604f4327829f0e163d649a68485042e38842519025033e3dfa251cbbb007a23b4251819f1fea3fbc7f6845d0ac9128e7dc8f1d22e90fae7e8819f229d0a7e053929100e60a143cd95e1142606bc2c780ad0746064401b8cd5092a58ac3bf866a815b05fc0be879b032206bc0dc80372bde0ff49468849308609ac2a188d1110209cc0568b852c350a160c880a7037600dc2e7868f053e0f6c99a8284853f029c0c881af037600dc2e7868f07fa4a34c21829f04d50eb612683ea86c3128c61e40b98aea0ddc3a38a62815b1bf40569512814f029c05c81db07ea575c15389d30752402460f42a783221f3434782a59e96342a0c5c5bf0cf902e605380b924ca413a05cc0a703221f3434780370386575c0e28139026e580c0fb869707b6037414286df0e5e4f0472080792a0608a447983f11f25029e01b80b9014e076c0ee83f907ea06d40d989d313164c341d582a50d2a1e9428f8823035206547c140a7817200dc2eb819130463e8c05386972c0606fc35a818b054e141ca3842a78d6a1e6c23f827f1eb9062ea9c849914a615e2053c0b9304662e493280372d6a06fc1d681392c0615ac9818ae9014e3102087c6fd006102e60c887cd0dde1a3c05c810f03ba0fe41fa81b5053e0a94142947d076a062c7d782470e5a147c831429f850a4cd4a109332821f02e401b85d703221f3434781f70d2e0f6c153829f30461adc42586df0e5e4cd405d81bd0a2a4f042bb8dff0b1a3c8472082290e263e64246881b021d02e60c887cd0dde1a3c260836103b60fe41fa81b5024e0a1415d947d05b64cccb0483b52bea1a7c05c84990e16388429491250e5b064c3f98f788a5340fc47f8fde86c306443e6868f045e0f6c35b828505fe201493b8ea706c113060c887cd0d1e13040ed83f5036a049c00f97070d720a12260d603006e175c0c884c107b606fc05582a7053e5964397872d02be14a42ac858b1c8229c45d890568e5b596439796030aef596435a8515095a216439687350a5a15dc24693112f45216628a96590dbe284caa29513092211f4713852d27b21cac1a044c1ac0600dc2eb8191037e0ff4b5a965909824d34b90484b83221f3434782859a161a3c3da85ad0b5219f43b3828483df1d9c3b981ee9047416c8428ffb00124232406c5150aed1e96af78e25075608e413f85568f471dfc32e978f0cbe37923c3c2bf10191d868fe882323c11cc68e291e1058240fa397c2db05fe5ad235ed0db135a4372260c15d317d09b6a64878704d90d6ea039345139d073626081cd06b5196e09c85568b9315cc2ba877f0895163e948806d12223b044bc456585864eaa28ec8b30e424f142dc88d289ef0fec1f981c32c06061221ec43d0ae5131eaeb8c1f07561104a7744878056296cbdd42b78ae6012c530419183221a3c15b8fcc888b1254ba88e432eb90dde39587310ae90ade0ef8190854b0a940c9818f1f150a967d081a520c107be3b78cd6832300dc0c881ef054a0adcb018377037e131c1a34377ac062dc407188652ab2198c282812708d214742bb872b0a590ade15281ef03221a3c01b81f70d2e03a415b98cf0f9e175c1eb9762868333342b842b7832207bc4798696854b00dc2e781ef20a207bc34b81910c0623ca0f7c68f054a3b1c0f79291006e5784b0185cf0b1e15cc99887d90ec107be0c882a504d600dc34781ef091e3fe20f7c4872e9a173c30184eb23c6) (ReplayFast.packedGroup 6 0x61a40154667b1aa0d62324d5f9253d18c630a87d48c53023ca3845618a2a5e821dfc7750ac1001600283be83e300140f8435d800a0d720c8c0050321187600286728aab00142aa410f800a043a046c0050119078e00281e2869700141a54619800a3fda018c0050061185e0028f588c0f00147ae45f5800a558a159c005056516fe00290568b4700144be45a1800a3c2216ac00505a9166e00297f28b2f0014738458f800a54fa2bcc0051a8d15de0028a0e8adb0014a234565800a551a2b1c0052685156600289d88aa70014b6244af800a12ba15cc005057112fe00284be86a300141a84535800a1c02298c0052bfd14a600294948a3f0014a3b451d800a248a27bc0052531139600286a089c300143a444dd8d4e101a26bc7690c51089e1138b468803100421c44c19f122c92251c3df1c6112663b3877315c1124e21082108923177c2e780bc888b0f244ee4419985a2a241db8a84834f57bc0d34227844e368a078cd9f079205fc07843a58ed20e921d7c1510f810e9e57a83df15c10e96363863c8537093c14d43198ece613216fc6c90daa2c1215ec4eb08890ade2e18666854f1b5c2d14179863205e200ec023003908ae055822a83d31ccc0f4404b80ea012a14cc6e505bd0a2e1e58eb483b34dac0ec417b82ca396204ec09d038905e61f18dfa8267032c776401d803a377a06ac0d509c1045635d8c7c809b2ffc0fb404b80ee3b8a005c6af0f61001600282a702f61d0c39b82992722002c34c87450bb232340d782bd0af20a942d0400580163234026817b022a002c15387c5057a3e8c26a857d039600142088619054a29340258eb91dfa17d4470924511164c8c5a0404d80163234005817b054e045407696e3319e17543e7404b9eea2cc200ac0d30515002e005804d1d6e002c0238015009a012c0248005082239a47ad814117b224c44d6400b801604cc75b400b8016001420898e917b203a40bd846f054e05e40af8ed100f208ec15b85e502663db44ab855b1eb63d1c7344133800a104409998e8856f00142088bd9054e05ecc7481792c2a3b440998539001629b47458b1d26aa166c734855b1ed90aa6077846f14e90a9e0bd800508223d4211ac25506b1085e9a4869b26d107362ef85cf010506463e2800f0322367c0e64191842e005c007808903220c840be83a7284e1a3434a818b2e9a53fc389805d002e57bc00783210f361d8c5178ae913b2158c32487808323085c4bc801703220c345ff4191802e003c04496c90ec614d4246853103760ff40b281911a561a24348869d0e6a1d0438982e106be592ca038e0e83230224b64800f0ec608d439d8190846b14c470a81650551085e00b800f042e4ab4a9c80170e1618ca10bc7c5039b1f24152412f80f2197411a401787ea005a026c0631be1005e1f9804d042e185c30c82a70cca003c1e983d507de1f3c2ed81bd0bb205ac097823b070654646e0967d002e01ecb2d8d311d2e3b6c706412f800a1044afc8e32809b0fcc10b8115042e185c30c82a70cca003c1e983d50c3a0adc3319519009a08d41f787cf0bb23af40b581cd037604ba0e6d655002a00140e683a4856f0a9c00783d50bb61f3a153c00f07920f5415b42958dbe4fba10bc3f5042e1e6424c4217854e003c10b83c907aa10643b182b70f9e1eec2ec829502d657e4097c1bf2d6a0a14097857f0f690ade3e282a48553154c2ca42a7801e085c1e483d501fe12643cc85d90bb605ac3e287bd2fe61aec41087b5025e14dc2d485ad0f5a364a10bc4990f320adc20c800f0bb20f2415383af2d6a06fc3b187bd0f760aa410b43af8f32003c3b187bb03210ade153800f0d2e06ec0dc82b70bb205ac1f9800f07123e3c1ea80fb05861ef41708d38854f003c15383490832128ca10806d0d2a1a7434680312d6a1a7c1e484932c5625e40df80fd0ada04ea1aec76320790a9e20c84a3284201b434e96b5001e0f543b18491054e1f3c0df85d9075d0a9e34e868d0d2a128cc5b8491083200c434f849328425b1400783d5096e0fbc153930309ae0d72248c68d0d2a1a7420c84a300625084c5b96c5001e0f241ea84910f9e1a3434f8493096e0fbc26084d783ce18c46f744c180ba003c1ae841d14ed128e24c869f0d3a1a3400783c909221a5c1a487bb2c56126a248c6950d1a1d8c2484499801e0f241ea82a4856f0fcc1ea87cf0dde0adc1f7840e856f0e247c780fb05860adc12380071db50a9e02e82a7083a288a248c7bb0565113e39e928e856f03ec1238f8f0c9e0e2417a8edb10be01f440b80a5056e3e5220cc3d3001d0fc65178530877f1d0408597f2874b26b47ad4389889e3b221c0c07500ee0e22153c411000a0a9c17142b783363e02153c5592a1d0a8601c8018853f01d46f04285850a3e940cf9100850b06240c98fb484571b0c2779766842f05e41df41f19d0a4b4c10b41a987ea494a0d3cc1f02fe00aa0d1c7870cfd065e28a96b3191215d20c8c2b92ef1062e13994208037006c0bf95ef074e1cec15b401b8ae6012c00d40ad815a400c873836b2389059e331812681732eac1748c18814f08dc11c80731cad00de36d87a328ad006eacb80b8801f003c00d8191006e0fec1f9830d2e8e029c5ff960301fe5784c51857306ee4cc4078c6070301029e0c8801b061a0fec00781c52d6a13da007c0a70322))) (q (ReplayFast.packedGroup 6 0x5fbc24083fb00ea3fca0ccc5db0f8a175437397a72f621cac057985301860a4c0cc80190eca097c6e78db30bb61f142ea97a72f621cacc2980c305261d9426a86c731a610ac43b863c84bf1e5412f82cc85271a8c5008db309d2634c924974284bf225c965890701860a4cbc4825f30710b363ca80c319b235d418e857f059a0dbc6cd857f0a1219bc6df84e908520e4635d974286df48f42da8d9a859b13546d942938c221b1c44b88f1259623ec48384753111066605798530bb65ec43b297a703162bc43638199171e348435488972596241c1e8978883335e9c57885db2f621d94bff86a70d8e1d3444b92cb11ea241c492957e815f5e9c0c580af0d520dbc174819915e2393c14997ff1a4106661b780af2f4e17540cc82cd1afa0e8465b42cd85d20eec2a48d73059a32d20ccc0af06de0ba42ea80190bb65e9c3e2819909860eec2a48391059a36621c8c3910a930eec17486cd19b5130e2ed87c52f4e175400c80af06de06640c584c319860e861b785d500325e9c2ed83dd10c20e82261c28309860ee45a6419985d20a0c2da85a703320f7491691f10afe0fec93a8dcf043e1ed20cccce10afe47ec0cc924286df02bc2ea80190bb65ec43b287392f4e1f140c5959117ee2f946078c390f2a0c742bf854907260dbc5eb8c1b0b6a488c25683531c110dbe1968848815f175400c85db2f621d9439d97a70f8a062c057836f2b222fdc5af8c0f18721e5418e857f0a922124320c3d328ba50cc9d28385249d15266188c390d8e199461592430cde1524320436f859e2f92057d7a7015e0dbc1678cd886df0dbc67083918b5a2b821b7c5d52f621b3400c85db0e760b3c5c08cb70afe0e4449288f511be5e1cbbe842b052e135437b8cc3057e0dba1c8d2b70ea2311c1e9857f0f121c5442a8cd2859f16b475d40afaf621d94bd385d503160e440578af12ff623d4492970b059e1a9c19d85ed0f490b3e5c78cf718a255f43c48d16815f0e4416780ae874335d46cd857f06df16d491642cf8bb60f742ea80191f76176c430831d07ba175400c97b10e765e9c3e283f507f21f845a18d751782003c2bf93a5253e482433295f906d643d2057c5db10c20c741ee82670d9a175400c97b10eca5e9c1d0816911fa21fc43e885710da0b3c1b78373015e0de409481c707ea1f846438d75081a15fc8e543a18bb6218418e83dd04ce1b34bd887650e765e9c2ea8853025257e492f8373076221bc435885710f60b3c05781c507f20e8494f86a710ba2204563485390c20c741ee82670d9a072405782cf10a621ec1d087e191023b5a1d0cb430742366a1cec31d07ba099c47888f710f61f8443888fd059e0e741b94861863a0f7413386cd300e5fec10f81692ad223dc09487e12f7e07223dad141239a17a48e543918baa00642ed97a703161ed45a08a9915ea2d3410f88a107ba22ec1e9840d239a17848e5418b8dce5ee43e3818b00260e442d684d38b4e2c921c8c6e72f72062c26995850e761f1c00994852f4e0c042d683910b4e2a3c56b85211641134e37397b90f8e004c3e285ad0ced062e37397b90f8e1f1400988612b0a1ceca4297a70602134c0c5800e89a70e445718b43169a148454d418b8dce176c4f297b900325614bd3872b28360f24346827f04fa062c712847b09364924269804513d9232e2d38b309177003c56543778ae60ddc28a9855281122c62319524914f091c379488d884209c21e6c3cd24a51ca639492f129220c8ca0343cd879a1f0c6ed48818d4e1d341de8875b13a1e82432c72b2039217e77481168fcf117c0a887e690b35574a5c484b86d60504a5e4849801e1cb2411c00f1695206e03f819312cd205e196800e900b032c4b68e388ff311c472047f385725de23efc1a529da22323ead55714fd12c6258940e8f63149454e47a58d9a21dcbfd47a3a6b220fc45880b08f1703e41b6812a82670b0c09944198dd61b9432343b5876a10623c3c5930b22291a39bc3bd0e6d0a4e14997fa86cb1e3c1b2477587965ca23a4c5d900250c7e18f87d08e8b173c2ec87450eea1d743a447758b9e1d143ba801724a51dd62e7838b1ee91676368861108ee1e54357826316da1674ab74749801e2cd23a2c5cf0bb21d1459a838b05491d1605185cf0716333c65c85ab1ee9019e10c82e700cd1d0e3a687672f811cf60518ab88e5b1cdc55b872d15451cde3e18ab516022a8c3e38ab70e5b2a840518ab2801b0da40a19673059221cc409883f001a27fa389d1ff223e479c31f90e88e1f281c4ef47018d5e1e8237cc6cb11f11af623b82b686330c6458d876b169d19c655184238b562fb2106c20d0bbe1f1c3e58aa30d4202f2106c7cd0f9617441c5937109d6177c106842303be182c3e3857d0b12020c55b8aa7155a2ac43388ab2884713ac2e8830f07164dc42ef847b1836304c5ac87532b421e2c0548aa9083a003c1de80830ec629dc28a857717ba5f5460e4393877660fa106c2830ba213ac211839304191ace3b486b2841b0e2c10644238ba20e2c275847b092a547c211841d09921134106c20d0bbe020c350c5890d37077c3ec420d841a56cc55b8a3715411136bd385d508991a662c487d884e309d4138421384261c3a20cc419202d1a3e245848509c91a2633f8ab71cc62be233fc4a315a20f8455046738f3a0ed420c466b9482) (q (ReplayFast.packedGroup 6 0x1dbc1f097c51282237c47a86a711ca1d3405183a52f0e5e2416789b1043a0bac32fc4591be517362e682cc845b1b6c32f822d28ad1e1e3a8876725e50b3622382cc8e6f05642e9451f8ec62daa1ccc31d0731062e172851e808b01140c5472b808a1e1a26dc04509b51c9602289f484e30114138466b808a19aa0d3c045034d0aa602282a881e301140784161808a0582097c045025d0fc602283f0890f01142434715808a37920f1c04503c5198602286608dcf01144f64309808a0c22369c0451f2501ae022806a89f3011427c42f9808a0be235ec04510f11a8e0228a228ce7011460f4643808a353a31ec04515d118360228f2c8b4701142d144f1808a13c22bcc0450af1176e02287ee8ba701145014549808a5c9229bc045133d144e02295ce822b011408a4503808a251a280c045178513a60228b84898b011453e44c3808a29ea25dc0450a01124602284ba890301145394425808a4c621e8c04514c90f3e0228a5e8743011452d4303808a0c0a1cec04514ad0e4e0228a5287070114523436f808a24ea187c04514810b960228a3a839b0114517402b808a00aa03cc04500f102be057922d0be648a2057c5e9313d017e3e187c7015e14da02ec00f00be0f3c0e6404580ba0114031c75d001d018654184c480bb0174022805f03be5d1a02fc5d309210176022805d14ba16a4527405d808a16b42d58a4480931d743e740478d922842022c045131e011c3e18e4a808f0114ae1898e808b01144cb8047130601240b4896f0b4e25d40ef97470b9e17444b586bd12d101260228997008e260c36486a700be0174030806312ba1dcc0248d9f24ca575c4a9894b0b661d546dd4049808a392a023c7cd12ea169c4b74045808a1f144c14045930e63444bf86c70f3a01240228047129e4c9c37482db05ca252c17382791d66336a023c9870e9a63444bf80610dde018c336895d0092011c10f975f0c1a4352171c6cb0a250b3e3b395bd2c1d0b36a48847325e2093c3bf86e32f1e1454212815900f25cd428a842502b252443bf86e32f1e11cc978824f09de01e214bc40d0159097e72681c283331f0c057418b911a50ca0bdc1770a5102be3e385d50026176cbd385d50f8a062c057817b04be066414b82cf001e2d1c62782cc859f003c57942cd95921cb41bc89e3167d0a5e1b7819982f61f14057818b03320ec41fa83d3052e49ac2ed87c5168e1d343c785d52f4e097cbd88765059a2bc45c68bf30c221b4c35782610e02087c49a88f511d6190c23a842b2ee90b363a68725059a244c4418937059e087c14942cf8a062cfa166cb5d0e5a1c0449685ab24da3cca149c3dd0da60a4a14bc5db07ea0ec42ea97a702f6097c05797b10eca1f140c58c351a3a5a6c66e8dcb04ce1b4c10f82939226497c43f812910ae5efc0e341998bb61754bd3817b04be02bc3e2818b081a06641498c351a3a5a6c66e8dcb178a087c8e283b920190a4e0cc97a70bb617540bd825f081a1f14057818b052e0b345788cf3171a2fcc10f8293238e0f1480642cd85c60b341678c0a85c730bc5df83dd0776484c2f19216859f0c745a3874d0f1e0b345ae83930e0224cca2a8509182d0b361ee821f238a0ef47fe4297968e1d3464c8cb316fe0eec380828d9266237495b4199af4e176c2ea817b04be10343e297b10e7619040cc97a70bb61f1433285d502f6097c057818b186a5a6c66e98831b9506660c585db0f8a1754bd380af168e05ec12f97b10e761904166840d059e5e9c2ed85d502f6097c206972d2f621cec18787c707060b8c7aa80c103324a7c09181250a4e29046448d4e83330e1c644829682f70a340cc83d302f506663e280af0316003c57980af0332003c1d087c5168e5e9c2ea836f073a302c6b88c6306f20edc4f143a18f8a2d221cec7c5015e2d1c2bf836f073a1f140578199031621f42d38c71076e3cca1cec00f11ba1144564436f801e1f140578ade82f70a340cc87c5015e2d1cbd8873b2f4e17543e3818b0c8210340bd839d059a0b3e16797a70f8a19942ea836f181635c41ee988286df5e9c3e28665168e15fc1b7873724490dbe1ee91cb242a087c92842cd95e233cc64c8bf31a2a1b4c10f857f27fd0a360cc85db0f8a02bc5a397b10e765e9c2ea87c703160a34166840d073a05ec1b78af119e632645f9821f0afe0a4c8ea436f968e0e845bf83bb06dd0e861d08b9d181635c41dd83dd28790e865a3857f07a20f7490a83a107762efa1e8cb4716ba0e4c1b743a1a396485410f83bb16b905ee2378ed102f64a7a1cec5db0f8a5ec43b297a70baa062c1ce42cd8332176c3e280af168e5ec43b297a70baa062c1d882cd073b30d468e8cdd1af2372c10f86d3073a637a166c2cd06de16b454b436f8e9a1c04496926d0b5a3cf439642cd8b5a2bca149c5b51a010a360cc87c5015e062c007872d152e2b7c5648af31ea62d220ccc6e70bb61f1405797b10e721cacbd385d50f8e1e64061819907f65f9c0e28feb052506660619853168e38fcbe68073049a0e0c93b8ff307ea567c018800f152e2c542bf828c815f5ec42ed97a70dce17540c58799015e0aecc2980c30332097c1668e3f300a5f34039824d24ee3fcc1fa959f006219cc0078fe71e22411a166c5db0baa5e9c06180192f621ce439583fb2fce0a4eafc98d3249214ca12fc0c32612) (ReplayFast.packedGroup 6 0x1060208f2700ca3bbc06b80011e62066c02781d1104e2024412889d02b2184c308968b2a6a03cc73c813b037206dc29c8f351c2e12a421d404180ca3bbc06b80011e62056423494f30abe03cc07e85951c6e177cb4640019e76052474f80651dde377402080011daa07ac793802d0086091c1218f071d7e055c0f289d70c96165c2fa40438086035c02786130c224c543ed882b113a10e429c95f9022638da016c02d04b107ae2048ef3091607aa000c23f000101060328eef02923a7c06b804f1bba016422c8f27081253a4779848b1e6a17a40f58ed5008205520f5d7010c9a07ac9ea84e482ab18543088223057e3c7a000c0d7009e185430880011c2e06f479a8f1f0bd20afc1118041908a075a000c0410c2a18441608223107e210c3ed87ff000202c20a7c0810fa105262348a7901da06ac73c823b02aa019477786150c2206c478f8e17019a0b0cb4087ff1086088c76a8a671e7501960a480651d3e05540a740658292019478383372bf238dc0cd82f71e621cdc7f5823b04a239e475f96a329c6051217bc149066e57e471b819b009e17bc2468df901a20bda032c25700c90cde0a48f3b026e120216ac04f0b0909662468df88497054c0a7c4811e750526795814f1d3e03641258f3108be17cc0a48539034f013c9ab4149829e3a7c795824b1e6217cc06c804f0c2a184cafc8e37005e052470b803d034e03cc0828e790306020412c41a78292385c01e95f91c6e00bc0a78e9f1e56092c79885f308be03641fb8f07009e069c41481d1001e277404141a7809e37743f48f3b048a090475f82d51da90526afc8e37029e3a7c795824b1e6217cc22f80d907ee3c1c78f8337027601d40a481bd1e4e182c204940f089a069c7f24337805e009408288851cf23b540c180410482362212cc7d1104a0742125c14f1e56013c30a861302b211ac79d8259023a109470b80e7007a37e4016807d04963fac09d95f901e638dc0c2876e8497184c29c855b0abe3cd47938f3f2ab654420a7c0eb02aa053c03c82591e75053e2368f3a82933cc479585f301b206f40db8f351cf215040c188c0828f003c460406588d203bc03241458c2a183c19b81fa827f184c307841480af036406b8f2b1dde092c2e940558c26183c20b404f809e3a7c0a08e55028e38dc07e814f1e62015c30986110c1e57e4a7985390a4e3c9cb568f24809f015c02a86130c1e013c0d58e55027e050c71b8f070c4a20f444d8144809f013c02b86131cf20fe478381510292050c7988e371caa06ccafc8f35036214e42af8e171e4e12a442c4145828a105479887458a4e3c92312c6150c1e5664477832d085f07ec75f409b8136618c7e243cd8a2a15d42bd858b08950a4e3be853901761764bd4800f0f8654b42ea87c52f6a2cc43df86c50526270c4e38c2518422ff46118bef077a10ba149d7a92a5a003c3cc877d0f861764598852925a25ed43e282931fd2003c2ec83cd199e21846d843cd84ce1e643be8529062e1a9c3a68881077a1f8c1ee8976852736d46d78ccb1a1a1ddc10f8267077a0f7414983f5238902ee00986df0bb2189439683cd15da02ec597952d16622cb44308ad88c4b189436fc3cd1bb51896bd48012879b189454894270c4a2a441e5887116621d3405d8b2f15b20f3456183790dbe1cb4baf8b2d0e8a2cd4370942b2bde0ca42d1474581762cbc4d78b308dbf0f2c9f4930d0d721cec0dd94610f9d189656c8b3110e21894396944d14162b0a312cad9166202ec597879b0a422cb431283212b8a004a312c87101762cbc59882e90d9a0a0c1e688b319b502ee58e80130176175c57f84770e922cd42d98b31144224fc46e8ad90c4a5c2c56146258bae2bfc2d98749166a21c45988a21127a1d1457686d5115a509c5968a910c2227ccc2740bb95b21f1459a80bb0e5a128c3128b2d043e343a312c01310f22b643e28b350176128c28a87730efe22b456186df127e21b446e8b31292e189422846df95b21f1459a84a30e5a10c459840bb90f2004c3e28b350dbe51343158279099a0c1405f80c301760b7475c887f0cba555c4349033026e3cda43fcaff0daa0f34438927713aa2a4445986af05962cc243ccb310f8a3dea17cc2f904de1b0c24b82b10156081c03c46698cd224344b0487791ba23643b198670e8e388a0bbc37d001605da438c3cd1665215e36395a890ab069408347e18d564d3459e47d78fae2c3c4dc87c716351f5e3eb87e11631214eba98afa8faf1f0c3eb47ef9c4a069a352c6a513a11f862d38b0c8faf26e458d47b58ba20af23c9c7cd1d711be63c984770df11dbe3eb966a8e53175cb9e46078c0e121466a46718392070c06f80c48b7b146419484e08847003c59143d58e5a16f4424867117d62fd43f08bef0afe108c5fb87c907aa2fcc3948bf929623bd45f8472988461dba2dec7e117de19c45f585bb0b7a1ca23c4c41113311ca63c48bf88ce31ca45fc86710edd1ca639486710f922fda394c7e117ea2fcc394867117ee2fbc445894111be153c28a875b0f691ca639487e18ce21f2c5fb472997e61ca45f78bf50fc225044de8bec8fc319c45fb875b0a2a2fd429c87fb11ea242cb5896fb0f6b494c5f8803927291ca65f4867117ee1e5c578877f0a2a1d6c39484e08f1306645f4476f8f862fda171d48d05c50e9600784fa843b))))) (q (q (q (ReplayFast.packedGroup 6 0xcb41418289082637e2004c473009e002470b80e3096a010441f882503ae177c73a400982be120477784730002395401385371c823c1c0048ed4804f185430880e91bf2009c76a82c10e1e088a013c64d004e13d44554027a7b200a4b80400791322244449884726b2209c0138e9f000e114c02c805308ba116c22a8f311e563cec79380331dde044c71b804101c603a470b8df913be5bcc15d82c1093e070476a40418002395430a861102be14dc7208f07044a3b52019c0071e76116c795845d1e62009c74f889b1022000472a804f0902057c0378e36800f009c74f88911026226441d80011caa001c79880a51c6e057c01980c701ae036402b80511dde3cac76a8e790552212c7834033814a38dc019889b000e3cc40008e55007e013c02d80411dde091c11f82431e0e3b5479d8ebf143a0d3cc2140418002395401f804f113600cc02d823b000e3cc40528e3702be174c79580411c2e03842398f3a8083001c79880a51c6e057c0138e9f112a1fd4448889d0066032c793804101ce37e403e819f2dfd032e3098611094a10da052c0271d3e226c40880011caa013c037c19b2a0101966ee8247047e090c7838ed51e763afcb8281e50c5e192c1a181cd09c1001e0138e9f113620440008e55000e38dc07a819b1bd5001e30880011caa224444e80d51e4e00cc44d80271d3e019473c881326b2226441d803f009e032c036815d1e0e3cec028805b048a09041238ebf1daa3bbc0f2806f05760b4c78f8e17014a001c05840d58a8e3be2028c6150c1e014406b80d11dde37e42a189a9050607e475f40cb9122009c74f80651cf210440658df9011215f474090d7039a57b4b6440cb804e3a7c4498827009e03442f7819f03a1019640980011caa013c77085390a8e3c9c78f878b00ab3b542b48f3a804f2264423803d004d010644d80011caa00fc0278465191208ec02d80cf01b6385c777811d1e7500f60008e550c22117422d84551e623cac79d8f2702c603b43fc81612dce3b54783823d1d7d009e44d8811000239540138e37020e205c24e40279122204c01980011caa00fc02786150c26056c01380f301fe1f4473c80811c2e037c01d812d02563cd478f854b06d20db42a28f271e0e3b54798824d1911009e019815b113220ec09380271e6200f473c80411bf222449ac889b0002395401f804f007606b479a8e171e3e03244ef80d500b60b0c795823b0ba63bba020c32d0c2a183c0728587050607f475f820704023224369403d865a224440988991076000472a803f009e1854309860f01f21f44040807f1c2e37e4b5a828303fa04ac78f8ebf06d20d3c783402780662244013803b1e69009e4488813000239542a280268077000472a803f0c2a184c0d781b51cf2385c07c814e804f000472a804f07f23c1c09883691e3d00060278ddd0c2a184c30780011e4a009c01d8f35007a38dc07e95f90a72010479394f30ade159c798845d082a2264449883b117e16142f38f2b08c657ac53c832d069608ec2174041807a38dcafc853900023c94308860f1df2227c449894c807b009c0d58e7900023c9401986150c2603dc0d88e17007a02043e8889100a900ee0d9802780023c9401986150c263a7c01d8e37004e3cd40de81b91c2e39e401e80cb010203dc0c187d11d5900ee0008f250c26184430795f90a72009c79a855b0ad63cc4793845d2d59009e01385e51d3d009e0328e79004e38dcafc80410a7200ec793402780ca39e40db8e1700023c940138f3108ba3a7c027813f1126209c0cd8e3880cb000479280271e62117474f80651c6e04fca8e953480cb000479280271e62117430986110c1e57e429c80412d5a3c9a020ce9f0082035c06c8eef04963caa020d5f90ace15bc29c80011e4a009c798845d1d3e013c6ee86150c1e051c1968763069614c475f83451e0e091441681d6804f056402096eb1cf23a7cafc8e37030604ec079802700023c9402780651e4e632424f88051c2e236c79580d92d190196027860f10bd01060008f250c26184430785390abe3c9c22a96ac8077000479284550c2210044478e9f009e06dc8bd8e168003019477780011e56036c027803b008206ac0db81b91d3e385c78f8f3504da0b0c72f8e06808300ec79880651dde000479580db009e39e40208f35036606f474f8e171e3e17cc72f850e808339e40008f2b00763cc422f85e7008206c470b84a71a1101060208f2700023cac01d8f310bce16cc0328e9f0c1610242308f2b08be3bbc06d804f1e3e19cc0eb882926ba161429c940f2fde11345dc404180023cac01d8f310bce117c02786132bfa150444e88bd0b0900ee01d8e790082010a01dc0011e5601947778613037204147f581b71e6a53cc78f85391c2e3c9c16195112ab600ea020c0411d3e019477780011e56036c0c180f7026602040a4413381ee010474f818300ca3bbc0008f2b01b604cc0a4ce17037a3cd42f5968a8267060c0328eef009e04cc78f404180023cac0328eef0c2a184c30881ab036606c473c8f1f1e6a385c73f82c3007a02047938e0729e61ff407980fd0fa600bc71b400180ca3bbc23480011d3e29e40d5823b1cf206c478f8e170586033404080b10ffe210c0aa8ed5049e3cea000c0011e6211a402085df07da0004798855b0bca3cd2020c0011e620104021c5271c6d) (q (ReplayFast.packedGroup 6 0x4e1c2d28479158a14449d397d730d60f1c13482652905047622382cd2ab1044e08980bb023a10443da411d82122b3c08e8ac9158204d455f97f512821fec08980bb26e22b14b7d88ba826b044c35080ba826704244958ace822704cc55d95c3022504ce0848acf0e7a22ea098c7cd020d047608e812d8f9a02ea08ec837023904ae3e68ac8823b1f24566411b8f9602ea08bc1090bf62b3a089c837159904263e187c71335041e2d380ba820b17c405d402988f64d34256829d0c3a1b8c01440fd8f8e02ea07cc6572e3a194a01acaf915ca00d45a240f7a39a47c4160904a81eb085c7cf40a580fe0292079c795208103ae3908fe081cf1c1c30c40e5a8a63242046c75f0119038e23e95a281c30a4c00940df8f3616f2038c74106b9012e038804a81b30b34ab840d78f2a0ab206ac6b7061103462eb84c6819f0f2c36e40cb85ca15e2064c58f0061031e73b863c814b2b4457183bb150d02865688ab9076e2b8a046c4270cc25f8203fc07f077a619203fcb77078a327203ec5dd0a2a162c21f8e7280df5084046406d8b0e262a034c839152501966148f873229016e21493070d76579c26140598d9a1b1c6184057a1c60664029965924ee2dba02ac2fb10022dba029c199264e5962028c0770b16140a027c58906ed010e3058555099101062398255179d00fe1729796807b0c941ac403b82ca1652019c7991e3100be23884ef00f100b603681250a7e49f2014c6bb0ebe10a4af3934d26362934238866c804f18245ca40098dde5462003d6030a560d2429895f8800700a42494001800239540178e3701ea0024798802700d220540008e55005e38dc40480071e4a000c24688551bf10026004802f1c6e000c01e8e9f033600b46fc80d100763c9c0008e55009e177c2fb81d11e6a20942a582fc8013000c01980091c2e0d1c3858f3a807b002470b803b1e4e00b46fc80011caa013c0d68e79036a206c79a40338006002470b803b1e4e000472a802f1c6e184c308849f09723cd42a5843b114a207448740098c2618540008e55005e38dc07a8009007e00b46fc807d0fa620543fe87d100763c9c001804f0066243cb3b89df085a0aec484823b04363b54118934500423afc03282451dde0aa47834033800239540178e3701ea002401f802d006637e201dc02d1bf2000472a802f1c6e03d400480071e4a00fc30a8613081200ecb788539007a385c03e8a58807b01040038f25081200b46fc80032da23cd401d96f10a7200f2020c02d1bf2000c0038f250076377406880d301923a7c7778e17090a18141688534807b00bc71b81a500023954027890f1dca20544fc934f1d3e5c4c0d68e788077000472a802f1c6e03d40048003007e127c25a8e170067032403e8050805f001c79285271e62009c0008e55009e00b46fc802f1d3e17bc068819f1dca0742017c0071e4a00b46fc802f1cf2000c23480011caa1854308860f01da056cacc8079065a08ec0198ebf03f620cc41f8f3b02c2299c783823d1da900ce12a8f3a805f009c00480011caa00fc30a861301f201fc3e9881500d100b60038f25091a000a013c5390006001c79280011caa15142a38f3509623c9a004c0071e4a00b4001c0031c6e000472a80f500123a7c79580d90be25a32001c0031e62001c3a2400980063cc40038f250086000472a80091cf203e4795804f005e063c08b88071022231c01d8f350bc616ba004c0031e62001c792846b000239542938e37004e37e42a48587001214e45d9800f0c3d009e0018f31000e3c940008e550a4e38dc07a804f0fbe06b470b400980063cc40038f250a4e38dc017846b1e56000472a803f009e15240d684890476385c06780091e4e115c31680ca8013503c92486e3026a133a001c0091d3e3cac0198e3702b6117c0008e55009e17b401e800301f239e4acc832d004e16142a281af1e69009e2f6845f000e3c940008e55007e013c45e88bf118622749a788a3004e3c9c230804109223c0c6fc80c701d6037c98a8eef1c2e139c17680a08083231441d88b50002395401f804f0c2a183c11d805b03f6036c75f82511ddd00f679585ed08be000472a811b00123a7c0008e550a72151400986011e6900ce0038f250002395401f802f01ea00f479a80410a72151c0198f271c2e503c067849f00a202040d78e7880a31854309938e8083000472a845f121e207445a85ed05a900f60008e5501ea117c2a285e70235002679580d90be6002471b80012dda3952019c0071e4a000472a85390a8e5a2479340099e56072c2be80090c1600242f980d908be001c79280011caa069c29c85471e4e1744a0740278c2618442a38438801317cc0038f250a56184405d80130312003c0cf8e79024637e4bbc9675115a3a32003c6130c1e001c0048f3108ba1052004c0070c26183c20a80271e5611bc0198e9f02c603b403c823b001238dc22a803d1e763c9c42081612dce20d478381451d7d00ce0008e55001238dc07a80070c26183c01985df2d1a014c20a4033801238dc0138f2b033611bc0008e5500663c1c0b2880e8067002471b819b000e000472a860f129a042430f8f2706d614e402a4027800e184c3078f3880133cec3078613000e1054239815f0c2a183c02c805308b611547958f2709023bbc0048e9f007a03b442080792dce20d475f81fb03f2) (ReplayFast.packedGroup 6 0x4b4017930680e703641fa81db011a0fe41fa81b303be076c039920b242e04a40bb807180e21922094c32d066a580c8564073817613ec0cc807281b3056410c83f5036206ac0d981df07f6076c0ee80d902521ae49a282af06b648ba094c1dd03b60fec0d981ab03620fd40ac8129242e077c05d92530266046c05281490b4e30a40988af68253367c93289d310a2262c27940d9817604a40de8eb901a203620ded7a9023f043c39640d98176047c75c8af9169e2b943b6831d06e6145443780d911ea2d14bc393bd12c905660ef80bb07ea06c40d581b302520fec0ed82db0e5a03dc0878eb909f64bc4068811f15f22d14572831d2ad1047e2dc8f8c821f1f140cc807321c602340e786950756043c2db8ad3160a2c0c5738861160d043e5758b2515ae2c8c4308b20811b04ec71287d680e716ec2da8afc80c72b6c0318cd30b5632ea031cadb0f96331c2d6806319a5007637d870309c90036105808d00f1000e3e28073003a1bbc190832d0f360e2ca2686fd0e221c2c38287cd023e0fe4a1392ad28a657bc087835904fe06ac0d681af02b2078c1ff8003268a1e0411d8655088610244f7800c823f1f343e28073003a01aa076c003005503261c3838500f101ce95687cd0d2a1e6c139803104fe09f41d0869f0fde3f8ca29801d00e606ac0d780ed0ae611042049690801b3fc400680c901a73eac81782bf206d00367be8fdb1f9600347cd40c98192216c44880d323f654f48f940d381a60bd2064d359110e277c1f2902f20760dac805407384fe09f41d0869f0fde3f8c03983832a2a13e2001c00328c901ce1c38073064227741ac811f0e0a1bf43cd80c90e161c4414595ef04225194262827f0c0d06e634f827f04fa190a0d3c25b0469069609185270c850596126824906b1007619087630f365cdc95687ef0d3e09fc0b2815f0a4e00741ec855508de1654b7185f71fe5059623783210ec64a7c1af816504a601e425d8a1b01da165445783ce831f095c700418d82be01aa0c1d589280505ee28a857682ef003c08b41638dde198a0b0c27b0b42159417040c784e60eac080942b0e661e6c190873b0a3a0c9c1948089018d0406139849681cf04041d4404d801e0fec18983f30f9a1f14026806b0a2a0c44281404d8f8a01343e4815d017901361fd87cd03220c341f9804d0e221c1c37f83f7062606344c980e702be08bc1c1856d011a057c9488779187e199a0aec58d0b160e0a0acc1e7312200ac35e80ff1b3d02be0579171315645ca0a7c30307f902d6acc80ff0b0e022405a412da69a10a435d9307093611c4a92411b825a04cc0a7811b0f862a72096c11b0f8e2a7208dc133023617142dc85c3151602ec546975328ce0564396411b825a2a5c08d8a9b200e057454c802d895a10a436487672ff21d344a0893f11be23743788783080a13542be8519260e125429782e5005a0814093415d825a2a5c08d8a9b200e1b2445c8a990ece5fe44cc94b102ea0b2c208857d022e0ec474089d082b32a1c7438a9482ab169c099411b823622e40ac875702a905660968a970236056450088b90eb61e74364894915325fe44cc94b12b1a2504208815111be502437886f3114e1fc406d968311ae16c20acc8b90afa52c454c411b9532046c3a881558eba045a08dc12d152e2a64bfc893f11ba1d9c20287830a2a1fc408d414f820e2a6a096c12d0266169c54d95c30a49052657a83bb1699051e3b3851f2ff104fe5848b4d0f5a2d22099c133164e04fc3e18b2881f357d407c4133827e2ca43cc8b25151e1d340a38b0d0a2a1df40a48935125a1fec936814f02aa045c9968133163d055628a85590a522bac18b837d2861053e1dd83c115d6156408b4149a4ba1c0408b83bb02f5051e0a28b23164a1d3409f8b29151e1aa40cc87c715fa02ec4bd95a7256d04fe592814516462a3c3d486c9027e2c340a78b270f9e05240a38afb0f6a1cb49b8841105d25d6458f41498e9a1b243b386a92b4a05241dd8aea829f1d743e581170f3e02ea09fcb25027e2c9cae187b8827f1ea43ce87cf270e162458f8ea5022e1d8c09f940915d610441dd8e3482931d3436487670d521ebcad289410782237c08b944d12c21cb20a3c85309f505160a28a4d083a2a3c0a383b10f922c9c1dd83c115d6045c71280f0828f0514276847b260e2c7c52684110f9238d4593414598ba2a3c3578afd0f8a2ca436a8145022e0f045928793059505165928afd0f8a2ca436a8a8f02ee1abc3b38145161a2bec96e82cb127e0ec41dd8aeb289a1cb456b8a0d16423a9c7118b1e828b2ca409f8aeb1d222b5a09fd44d115a1cb456b8e87164104d6b858ae482671d7c21484ad03d215da098d7a90bb21f14a96872d169221845a1412b8ec6186c3618763283e04ac13a827102460fc2095c6c3283e0ac415a8207015202ac0e68502822f22ec089c117021322ec56095c3159a04240988ac88213044c55e8109159e1d9c56095c3159a1d34bcd893d0fba24fc46e89410ff604ac39698c107624fa4399874730ce148a095c12b2b862b34560813302262af423b8109159e1e44bcd8941127a1f749328a8506ca1abcc3587170f422b141d895ef081504ae56081692b862b342d380bb071604cc0958109159e2b040898abd0b8a11dc36a879112a2255498782b7128224f455f92e50fba))) (q (ReplayFast.packedGroup 6 0x2d3c5728867015a137c0128b3c80df5c8417f8b6f040601ba036d7c71d8d00d60ef801f07ea001400d806d023a494c007872d02ee1f3c5358f2308561fbc3448c29006a126436b92d5296624f433a8af0806b647c01a406d83ba076c1fd81df003e0fd41fc8005001e006c75c800f0e5a05dc03680710d12034cb4c87ee80e3473490b920b21e63fc48f88097018a58fc856406da68a01b490b920b066646ba036c68900e21fbcaf78e250f9e008c11c8231109e1dfc328401d8932248200dc199003e006c039801c8037073c34a85d90f8a06641fa801f07f60774063806d00361814a8f40738efa17648718199003e008c1e6401d8efa176487197a90ce2138c1e64005803e00142ec81992f52438c3be97b5079a008c2718670800b1d7428a83f5000a06bca2981b50bae077c3e781db03ba014403c801d1bfe038c03982c701aa2eca00ec3fb003901ce0398041185101cea2982a48083055405d401da8a60a9405d8c2902560552002c3f5003a1de40d681df0f9e0fe400f80050e764a7c05a80ff277a1ad41728377006f149c24d4005803a06b40ef87cf277a007428a855909c6007c0ed81dd032e077c3e783f5079a00dc36d81650d6a001200ec1df0f9e0fe41fa801f07f6076c0ee81c9003a0d5c94f87410e761d1c19183250af604a4048803700820f340399698803b007c0e481df0f9e0fe41fa83fb03b6077400e8515032e048c2ba80770a4e02040438091018a024cb4740918182121a043c32303fd0206b5a9659010e1adca0f848680ef065c03b81c90186020417c96b48103065cb598077045a191c9e9968e803b007c0e481df0f9e0fe41fa83fb03b6077439a959f0efe49dc020801d017e24bc13b8073034a15ca039d2771c3a1cbc0e480c32dce191c22497a2803b07740ed83fb003e077c3e7873507ea0fe4acf877f24ee01040e49453003a1a3434a81e701220a0433882070e2a3d5c21e401d8efe567c39a87cf0ec6007430b80730ae6158c06296590c8e008c01097db2fc202cc22540738aba6204b2c8cd480830724345869f012624bc33884bf095e15cc0208f2e80df0924097403d86d2050c22740258a2a12b49a6864b0251007e1fa803d004a06c41fd801f05b601cc0d581b303be076c03780bb037a1a240688eb880e31f0cae1868880df494c0d581b107f6007c16d807303be01bc0708d39009606540d1406f8356003c6cf81b107f6007c16d807303be2ee42d680f4807b06c41fd801f00e606ac0d981df07ea0fe406982db0e5a003c6cf803d01c21f0c69c403d81a60f5439680d3007a0f7c60e816f221e0d9c88d403d97ba05bc01e901280973dcc88582c9201d00f68879115224608fc05b402583620fec00f82db00e606cc0ed803d01a61cb4012800e807b076c09d81df002600f400781b107f6007c16d872d00e606ac0d981db07ea38940878688807b076c012c3f507f201c200fc3f5035606cc1fd81dd003e4d14012803d21c6510411c840d0fd662e40bb96030f860abc1da8e1e807b009400f934500e606ac0d981df07f6076c0ee804b047208c412680810d12003c0b283570e821d1c0378071007a567c77d94790aae1b042a9406fa68a2d4c41792530f9e1b6c03740818756389434a827f0aae04ea025d3450fd662e41578e48804b007c9a281b1035606cc0ef81db03ba020402594072ffa19343fc8e41004a07b426595c11cc23ae4081835f001d020607090e3081a003c08f404b803e4d140d881b303be0fec0ee804b055e1fac7638239268a51e435b82b104ea4ef432d89ee8097007c03981b1035606cc0ef83fb03b6077402580811459012e9a2804b019a003c0bb9603074a1cb419c949101a20b0c11c8b530fd62862066c07129221032025c04b001e3ae2025cd9f177238140ac8c0507ba341c2db8cec803f01cc0d881ab0366077c1fd81db03ba012c03c8e41145a08a4124801f2f5204c4066800f07f6582498696a70549033612486b9261a036475c80cd06fa0592066c1772c060332098c1390dd61834170855f0ade09ec1e840cd8672387c14391b4803f06c435c81ab261a01cc0d981df07f6076c00995f9027601c400f81772e0e03340cc87c50f8616545ca83b50299033600780d9074a20ba025c1b10d720fecb0481ab261a01cc0d981df03b601dc7a083f9019a003c0bb960302620e9403b8f41009638fc75c404b90161a740254131abea397470f838f076a046492a40d99faa2a72066c0771e8201c406687cf0f2e1a1c025d6090dca0a643bf843f02c2012c1d08570819b01dc32e829480e70fe40394081a88257042c58515054501ce039800f07ea076c0408070816f03343d183b910b610d2040c1b107f6036416d83f5035601cc0078d9f0366077c04080e10f8602dc69c81950e6102de16d91131ee644741ea83bd0b31020600782db1b3e0204098910d224e44648898f73202204f412383d5093e0ee405b4131801e367c0ca808185b6485c88e903f23fa47848e280810582091cb7a83d5027a1bbc0b7849f25e21b3c5ee80b71c22605a06cc073001e0fd406c81311d9a567a098c1db03ba06cc06c83f500e6003c28a812906b204c472081ab2252065490c41599c0a33142db8caa8263145403b858b05463992094c249268a49dc38a804b05450366039800f07ea02360ed8070805f) (q (ReplayFast.packedGroup 6 0x20a069c03128c102462d68b3080cf1964127406187761672018c7c70efa004c018824900ce00c4084809101a601841e4800e80c3018409783c50b5207ea033c03100ce15fc57085ad02b104be3dd922282131ceca4240d38e7652143be801900621f1402c812880c3019c0cc989a80631ceca42803100b316b4020403ba77e00ea018c7bb0f8a019c3bd8031034a079c0d8857f0332072476781a88063019c3bd877d0e721ceca428199001e08e4a2683c92836367c20687ef0d2a1a7c111805f0062136400f83f91bfa19e47b3403182d208e43cc801900be016426c80310afe05840308196806348b48c4922323aa085491e82c9033a18a40188f7c80cf019c3be87c70025019e033877b0efa1d9439d94850f8a034c0438b9f17362e743a686a701ae2d5c9f4944d07622d9c4fb87a081af1a9cbfd87a511ea24942f6833a81a7019c2d6877d162e1dec3be8b130efa2b5403387c501a61df439685211629034e3a6877d0e764fa4a2683b10e022b54084893306f25f2a033c77d0e76075ca4280d304ca035c3a8822900ce1f1409740678ef61df409881f903ae1d9436386a92ebe4ff4ad4806703d909963be873b290a034c3bd813103f2075ca2681ed0f8a1484097425b89c25814a088636826b04d45a74259969e5d6c5a59427169e0f4c12c872d05f61b0c0958b6f0afa0d8a12cc3d315ca1b3457c8267169e0594355860f0f1e0c741ee887710fa1a0c95a859f1651095e1f183d484a30c94af4424f8db61ac43af97e10c6a4d149c9983a827f327c0b240d58b52035200ac015027d052600a814880b3005402c407f802a01fa126c0153229092e00a990480cb005403240a5802a0292050c0150141092600a8ec4848b00546144243802a0ed211ec01530e103ae00a80ea847700544104239802a626211ac01506c108c600a832a817b005405e422d802a19f2114c0150e4d03d600a80f4844b00548034223802a3e1210dc0151a71085e00a86a2842b0054255420d802a3862105c015142d081e00a8c3284030054c8c41ff802a0cfa0fec015131107ee00a8cc283f3005465b41ed802a303a0f5c01519d507a600a8d3283cf00545a641db802a2f220ebc0151af9074600a8d20839700546da41c9802a2c9a0e0c015153506f600a8ae2836b005458c41b3802a2bda0d8c015168506a600a8b08834b00545a441a3802a26320cbc0151b49065600a8d04832700546b3418d802a322a0b2c01516a1058600a8dce82b30054670414d802a30e20a3c0151bb1051600a8d48827b0054612413b802a30f2098c0151ae904be00a8d788253005466e411f802a355208ec0151869046600a8dd6822700545e64111802a3472087c0151a8103e600a8da081ef00546e540d9802a0f6a06bc01518cd035600a8bac81a700545d040d1802a2e3a066c0151789031e00a8d928187005459d40c1802a0a9205bc15b031902d600a9022816704742e692f1292204dc305824f09e1029e2c985910739025e04b8e6d032637b204bc189033e379a049c6ff0e0e15b2014c5ab0b1200a434d8ad280532b843a687cd15be1b2424c8ad70b8a11dc01493870c1e018a014c015010e1abc38e95a50e5a02941e080290211021e00a8b81010e2de2048c015170216b454340878b562a1a03bc75f00ed02062eb866a80fb0f7cb61925911c501de256944301f101ce3b4885680e30734296406faea60832036c3fb018d01a60d1873080c311dc21985c11152574a025c6a700c1011606980f680731ba496640359f122ca2014d44d0eba0292012c7cf002b1d7400780148037051c0314015802a1afc00d96a70225006eae1801b004a1cb400a876700525aec4e040298d7e046492a87cb0176006c3e48af3002a2bac4de894111be009439686d707ae2a2417486a90de50096c1280150eba044c3a8801b0f9602ec3b387a924a60f5c29287c912ca04cc4de8941127e1fec46e932d005215fc3eb8515080a0092014c7510ece1e0a012caef01462b6a00ec0452b25006e3e1801b0f2e1afc92994eb0f961f241f996a70762003c59e8a9d16964d34256802904aa07ccafa8e85025a19a434982dd0e59006e00d87c32b861d740078af880371f0c3e4801b0eba208a00dc6bf2b86005492987cb29d65a9c1d880250036007428a803925fa312408885a90226100c54e401b8dbe2edc794801b190100960078132803b00742bf8b1b174631a40b7801a803b183c007817716360c6428480d680370c6c996826307665fb200ac01d0036570c00a83a6803b00541cb401b8f8600545a795c3002a2c94a7587c9168e1f2c59885b9302a24f443d80150eba37da00ac8170eba22ea002c3f524a6077c00d87cf0dde00940da81af0bae00140bb800f07f20fd400f83fb03b6077400e879b0fde57bc71284d12952274c1d483ab1316008c28d841b0e5a1ccc39d869500f2510c2ab823b042a4b4403483391d3a068c00a804a803b02ec1fd8efd18521d5400e872d0d1200d43b080a110320aaa01ac6890e5a1ad42d980bb268a01a4053807d0efe390401a82b1055e1a7428e811906365c3c1db82a70fc100d62d38144803b30a435c87b1076a1abc00e85a71651009600d81df000a003c05d817707f20fd400f81db03ba00d403681a90f9e134435a8efd18521d5403787b1076a1abc92e801d1266) (ReplayFast.packedGroup 6 0x1b5c96a893f11ba250446f87cd12ca1a9c3a1801b0ba25e62052c02d002a029412240fd80c6028c59c4035802a09140168035014b02ec2d384c0806b00d4037826f0ee20054016879530a61f3477e89650b8e4b740a3893f022e0f4c9fb80a501460c745928b390a125122052cae121fe018a01ac035014a02ec00a8ec2814b01bc016985307be1dc400a87cd05be259412283a715a61a9c00d874d03a501c605281e680df054407e80710bbe00b408d826302aa07f40d181a5044a04cc03781a908ee16c415b892911aa05c40b986130c6101be9b880c32ea601bc1f082e92b3a010a0aac07101fa046c0168e930ee2005429c806f05be1abc1dd82630f2a2bec3d795a5128224f438b871b10f623ac1cf859f026505463e6807081fb0054038988b005a005454e824d02ca2d3c3a687011266237449a88df109a14e418c82630d5e26544c8833b0f0a160c2c08ae506f603f43ed82ef30fa1bda07ec165169e1d34380892d24da24cc29c831904c626544c88795063a23a42858b290a1205c40b9831e80e302ec0aa8035848a00563e287c7017600540cc8071160a1a9c583874d0ed615fc01a87a12b7624ca038c7c70176005433b81990f8e02ec00a86cb09b201c45928035009501c63e380bb0b4e005629c81990f8e06a405d87c5002a069407e80c3003206c43bd875f025a12b421489e908fe079403840fd834a10cc36880bb0b76079c2bf871881b7028c56f408585ce04aa016c0db005a03f457c402d81b602ec0168ae72ea61cb436b8af50ece06cc3a6896312be4dc457587b515de1044355855115e626644e497590bfe060c2e1824705d60eba016caf50ece05440d980db017600b4042415181b6054406d80bb030e06cc57a874d318224b4922893311ba1a9c06d80bb0ece1b24ad285b303be056430584eb15ce5e6c575415995ea1d9c0d9857d0675054604280ba81b70b140d94073815601e201ac035026601cc08b957d003602ec57e83b10d4e2b5c58f876d0a9e21dc4834035820e006e00d8ae715a21db40c3802d95d61a9c039811707625e6c2e2851f15de55f4016401b8d4e0eec08d87c71dfa00d4039811707621bbcabe80db0146171400d40db84b22cf2039c32d0486036c1db807315e227c410086c302a22b9c57585a70dbe519c27593710fae4c6c57785c30f110546196824301b60edc4f882010ece1d4416286df02a21f5c96e85c7127e05d446e84db15dd054657585c502ea4e1c57740db83660c6c03981b1065a090c12281b303921f1c05d952d0f2a06d400c876b0afe142433780c301431d7c21486390bb614b2039c32d02b20cb431d8073014a0804121875127fa0864993872d043e0282039c3b713e20edc4b1895f0d4e0cb412187510402036c0ac93fd00e60afc173872d04de05420acc3790141036e353878f0ed21b1c3a8960f1a1e28a492589b1059e24fc11f85ed01b60dfc197853d0f8105469fe977f2b1a086449282dd11ea237c37584d715cd02960d881510ece1b240e481bd014a3a1c08b872d06f23f64ad693fd0b66171421582190e9606a20a8c1b10ea2045c052c7a9037a0914743984e80230e2c35386c90ece028c377895912b62b740ac80111452336c1d880a1014a0df43208e2300c500463a688dd2efe0dd43b3833b02a21b24965977d08b25e1c120821d01461ea437782e700224fb406d804b07620ff40ef802482b31a9c364874d0146256c4ac821d0e5a18443c88907126624fcbc484dd0f42583cbfc82e709aa0e342d986832fde1284569401185da0bbc0ac84dd0e9a1d9c36486a925962374bc3977d06765dfc22c81510fce37cc3ed88470782227411082cb0d660044a8841598e9a1d9c3648907120a4b2c46e87dd2efa0cecbbf925d0cbd0536141824d02ca2be43a68701125a49b44898ae4828f19d449e83b70f664c9492d41318e461c7c97540a98d861dd41e58273092e02a40ef942b07fa382c1b740918172003c098814d284e02445f183d5029a30ec50a877303a904c609881470f8e2cc42d48196828f0244098c00f0172509c0b086cd02621a9c27f839a8263051c0e88159032e099c0b789188173010c54c81db0b5602e2021c04302620ba43964149883a130c7af4131808605243968b4f15c21aa424c83e314510206a608b4e808706740a486ef001e1d8c04082e9187605345f186c9289e3a4449683d5248a1e6c190941b0262009434a869f1802177c0ef833109d6010a040c00f02921aa4377818903ae30ec0a68be30d92513c3b98e91004a24d449683d50bbe237c9228d9f2bde506c71280bd18321bd4bcd817f0d2a13540408c008313003c0a483c9142a0fd41f9914f07d606240cd911312f2423a0ebc2830292075c37781ed004a077c0fd8a1522c6026c0c4911c83f700940ef800f1b3e026c0b085ab305d026e8f0809b29fe3f7a0f6c6ef004a077c0ac814707c64bdc4a0884d01360a420ebc3c502b2051c2fe92f6833b0524377805d004905864188146829306741c5816104c20ba43e38b310d5206640eb8ae102922c1c1ee82e30731075e0ce87c716620ee42d6819d02c2098417486a902b20f743db8398833b1f1c598819d0062078c598800f09a6079a0ced7ff03a102463e3809082c31f1c5989591029904c697b87732f363062097cb17103e0a3c59841098b5a)))) (q (q (ReplayFast.packedGroup 6 0xcc077c5ab12c9029e05380ef083a03c2077c00f019a2d2c0bb8adf07c61e1a076d7a901320f4c42440e9968e1d9c6ea8cde815700cc066810700e700cc2d580cc8043008468a405b80423712019c0ab004a02ac6c380731ac62d1c066874d00660a3402d40798062078a019c0cd00f2340401881e3006502ae3e385df00e602aa06fc109002902ae05e8b22814321ac436887b127e24e433d983680e701cc65f80cd0142368c3b980ab17521abc21188ad289a2c8c7088c17078a2d1c1f18edc815701cca138422814301cc28a877d0ab2108a04cc00501cd01ce680807300f303341de8b2280e7016c496926d1646340406683bd044e5ea4799405b819a4e9c0108d8e80a30084641403f819a00843c6403398e20f0c5914021804200cc25682030bb6396a019c021005e0144256934d04aa10a401987ab0a5e164c7a184c303b100ce01780cd001e0102010c021269a12b412a803f0cda1b8c9b8847b005e016c01981f080b700849a684ad04aa00fc115807902be028201fc021269a11c49b54021a69a008401f8473014100fe256802104064d3412a84290ebe00fc2ed852d02be01cc08a403fa69a12b412a866d0042080c028802f0ebe026402d803f0c8a168c09a4099a69a12b412a866d0ef60092010c051005e12b49a6825500420264336802500ef1dec3708076813312b49a68255005e0a7a010c4ad269a09540178051053e12b49a68255085219b4010886502be3782010c4ad269a09541078021085201dc0ec848309fa49f2045c6212e8a355a02dc0df026900fe256820308521b4c0b3803e805f12b4102934d04aa10a435d802f1cb614bc39f8519039a11cc1729307093603a404580791e86164c94a8662805f12b4102934d04aa1d7c091812505ca016c0174075885214543af80990a66580c3cd934d27ce037c270880d00ea0c9c1c88645019502663cd93870a2a12b49a6825508521aec3af858b0b1a3d0c03c877f01be138419383932822140406595dd01561b8ca8f93f3068e0e8c04c4051a70e00949a684ad0ebe10a402894091e861dfc3cc80ec80a303bc28a84ad269a095433688ab00a103be07784ad0a2a1dfc1a58e5a81df4e1c01940ed8a2a10a43af8e5b0b7e5022073c5d9016d03360d2823b0f8e04645a3823d01ce06943e3811901da033400781292e6e0f8c08e40e782521f1c08c80ed022224fc46e894111ea039c5a3970b031a5134456811d275a03da076c0f901da072c0ff85b70232066408f40ed81ce16cc07c87c702322d1c2e2811f01da1dfc094823d01ee0c04743811c81db039c5a387c702320014094823d016603dc1808725023a063497b936502f1039e07380ed0231039e07c80ef01ce072a077c7a90bbe02f40d240ed8f8e08ec0d240e78b52069206ec7c7052603742f885e322d103768b285e5243d02de3be87bf0d2a1a142ea87c70f3202dc06e85611162264c14940dd8a2a03742c683fd05620d446a640dd8b1a162c1ce40b78f8e1df42ea87bf139a1fda029c053039e1a4c34287c503320714bd496590f8e2612029c199038a02dc3ac81592cb2399c39d80dd0386438c09a929f06be055c1fb8eff2072014ca1040b780624fc203fd86300fe092c0b982568127024c71287ef2bde013403281990f8e0b9405b80ef2a3205bc3a38314816f024caf78e2505ca1fbc011841d298e052a049c065002a0fec2ec81992f523a3c09c81cf2a5a1df43e380e10f52005428a8693009a0fec096966f0126162c259951f1eee5964bbc85ca812701341fd89930ae203bc3a74065809a0fec0358093004a00b408d8263026600542c487d9270e259412280651dfa3a8c07e8b3c812701ac3f780232be60134049841d092a180c01240938fde145c712806b009a024c735841d014f21942978559024d024e3f780231c4a57bc9f487330dcd01ae0268025014e0bec396830b060e01ac00a802d0d12259412285150d4e5c3c281811680d7013401280a70fde5214011836e809b0fcc3e6806b0f8a0574049830d009a0c141fd83f70e121b7c7de8fc301d6128c124406b87f61f1405b87cd00d502de0268015016e024c18695ef2d2e045c18883fb2e3e1cac38487e5020a3e7205bc04d002a02dc07f80e6816f024c3e687c5016e049a049c30d009a0c441fb870d0e0e05d400a879b2bde367c4ee8321012603fc076835882eb01343e680bb0e1a1c440ae83fb1d1105ce07a83bb16a505c61c58064824313641df8121123505be7f1961082c3001400a4159830a0052062c9fd01890446c0a9499168d03361d88129034a003c1e483d3019a01f408840458b52086c10385ad045a0834022415583724ab20a8c161169d05361dd8f4c828f16ac08d4135801e0052052c083002b00543eb406f969e059435380150fae00b43a6806f153a0934131814d0e021cb449a8933125a23d446e926d15ca0e6428a9809168a602c5858b29203e1be459e959b000101be3778134802b01bc3e680bb0036005409f406f802a006c03780a5026b0964abe8b3c814b006c00a80a5169503cec2f8ae4814b005400d8165005a045c1aa893311ba04d201ace870361006e00d8b2500362b8401680350e5a0f843b886d725aa24f400a82450cea045c49f806f0a1255f459c860f0ea603ca00dc015048a1d3401680a503be00d439683e10ee2) (q (ReplayFast.packedGroup 6 0xcbc29d87ec814b07041d88117014a02de06195830379029600095ef01ca38940bf85008147000402883b1006203ac03880a101da079c11283b1000203940b481c90ece170c15b804708ea135498340a180024fa498686e52bde1ccc08580ca811f1f1c0a285a90351010e0188199014602846cc8d3f008604bc05285bb0241010e05097a90086023c5d540a7806e039a050c0a10f8e232a051d52d014200c406f40a18f8e065c59885a903cd023e01b8098811717647b183948103064c1de8cee80a300dcaf7948524ca0194a138273001e014403580810fde1ab41fe81012dbe094c19487470e761ccc01b942704e61e6c36185a3056253f4552841f04b6191423380a700d902060328037284e1e6c028806b0fde3894a4295ef07fa1ccc39d8747016a022c06280cf0412107c12d80a10b4500de1e98080805700c400c97a90bb21df43e382a10f3200043b180a30172592c3f984e3057200ac04790e30f7e02dc34280d1006e09aa068c001081a00b4396811b012601a41dd805a81731f1c00c85d90542014a051c0190bb21df462b40818796000200dc0a30035012e363804a80fb01b406d4001801e05dc00a802d0002036403e80810b9e02ec09f8245017200b2040c00f002a00040b0817707620364016807d01a202043969853048a3bf436580b50b121a0430540d180da09143aa802d00422b5cbea8b28810300b415d8689122a220c4a2887d01025fc4079407d8f8e176403b80e92a5a02ec02d86a710ba3aea02dc1e7037a21840d8400181a201f4000800f005a05dc18d809302c2016c05d87c700da09143aa8fbf0d4e24b493683fd070203743d8814d2e1a03dc0b4868930ba3bf206ec0150f8e05842c4824500da3efc49988670c161f64049802d02c209141fe837513d607cc157848f002a05841228755012600b418d83fd06ea27ac0f980dd027203bc0e282af16de596207bd26d005a098cb8686f91a5103be122802d02d25de40a682af0f6103760e1825f09c604342e440d180fa003c00a85cf0176024c02d407d801e090c0bb802d076e00541228079813201da02dc00f002a177c02d807d001e01dc0b0819907fa03741c0984300f101f602d800f005a01f40b281bd07be07242dc921680fb003c0168c9f017205da02dc00f02ee00542d985d902c200b418d80d102ca0ff41ba82a7037a0f7c3b9805b06e22e9c03e916323c2050411f850c81a3327c05cc5a717162b5a051c0b9046a0ba404380a301a103b639682e90381006e08982e902750036006801a804b1bbc01240398dde00e2018c6ef006101ce377807281d31bbc07640998dde0262017c6ef005d039e37780e681c71ca400d40b78dde02da033c0670035000e001801a804f1bbc013404d809a006a06dc1910035034e25b801a819b18ac00d40c593aa006a055c507003502a64e5801a814f1bbcba140a18df6006a045c6b70035020e37786ec80f31bbc28240778f8a006a03ac6ef0cc901b63e6801a80cb1f14018400d87920c84a0d804d000612dc0d395ef088a0ff41ac815b03ba0034108404980921f3403a4049909201241e480250fde1d8c2c4861a804b00c4012404980621cb410d80bc80730124018c01b0062034cbd4801900da00e405f81bb261a4994a4d87330c36085a018c0650062078c42440758e5a086c09e8021182101ce3498685097a191c24195252ea10196032806d87e6024c03c800e80cb006c0368079001e01cc032406d80da01e43e3800f008201ce3e380e103320aec00d9485079649940288327013205fc1fe86ad003203141d683810a0a0bca036c0790332006c36682bb0062003c0bb81bd03ce1d44b2b837901865d7c35d8075095a06c49a286e113d213dc03b406585d2046a030c5c51f8d016e1ef80a080b31f1c0a840558bbe0162028c3cb00d900fe28c825080070f2400140338a2e038a014c3d300a900862d385ab0175006e00d805119be008400d8ade8043006c01080510156177c01980cd001e02f4a138028803701cc0288b4b00362c1403080ab0042174402880cd09461cb45a3874d086224f415e841d0fba016c3f783b1007d01860108051259e0fcc032402180a200cc07780cc8037006c05580210f8e00cc066814700b70f2ca13800f00d602a2010c0ab003600840668033168e016c2d580da80b700cc06685ab005900863e38bc71a3e01840418021264a016a041d469019901863e385df01062d2a02dc7c70b12337c4898c3705f6016c1e9812a80b71f1c4114021819a4e9c02d401b804202ac00d80cd0d5e00cc03085c50daa022c5a382cb078a1cb2045c6d50066171406686af168e0b2c1e283bb078200b4a26817680c3077c3e3849f019a35ec61b85890b9e0ddc0748cdf026e04e45a3874d00c2347ca26882280c3145401980cd063a053403081691b9a07143bf82a3068202fc18187d4803702ac2ef853900361f1c045401b804202ac36a87a9006617042848539019a1abc23b85df017a2d1c1658a2107620f0449e92e50b4a05a400d9453261a2f52045c0bd169500860538021015501463e380aa8043127c2ef80330f8e02f40458b4b168e098436c80cd0d5e00cc23b878f14421d9cbf18e9302621c7449e83c10c1e4b94028802102da1692053c0ab0f8e162428a85cf0db2127c5a3804f026e04e405380cd0f8e) (ReplayFast.packedGroup 6 0x242bf920121d648548f483690c7e050c947912110e606b4443904305860fa2004c015016a007402383f90062000404683fb065a00b400b8009003e136431381e8803f1c4c9094009811a1354013846308e2002459b801f0d0e02b200fc1f9009632c200bc015016a007402383f900620004046801907f60cb401681ad035e438c00b801f00123d0414b823700d22f6a00fc33d2426479c01e90e8803b02d40cc802f016a00c4016802b004a007400f85bb0069007e00a80b5006200b426c80990032007c2bf8035816a0264018802d0b52064a00fd23d248611c4013401d816a00c4016802f00560094000801507f6026400f81af0b52020401f87ad003a031a012c025016900be05a8031005a00ac01783b901a900be2d48194805702d401885ad00590096047810e802f02d401684d900bd005600a8025002e5ad436180b5006e015a012c025002a003c3b18045016a1e643dd87f2802f005c01580b4802f00540228017132602d4ba68199014e071c0b196ea802f003c01c802c802b003c00a8017079200b200bc02f006a005400b8045132602d40cc90e3038e058cb7581cf00e61582017c02f002900d601a8047833202d201ac045036e005400b803506ee05aa01ac045002a005c4c98fbb016a18a40099461006a548200ac04504d603fc05a8031046602d40708199005609ac0078763002a071c87189932bf2186c8db8560802b003c3b180b500621eec02287bd056603840cc802b0d86011c1f38fbd09b20052023c00f0ec602d401887bb008a1ef415986bb0d8609ac07f802b0302138c3bc85d903325c64004848b04223a041ac83f71cf65b0493f8632808b01141178017016a00bc5c880e10bc20a12022c047001e011405a805301161764afc81bf2d6a1b0c014404783ee1a5c022c0170083071401b96b4806b03fc119402f854202d2016c0e101810056005820b078a0ee40f540138022004c3f7800b001e00b4a0d942700065ad404f4013805a002c00783212bde0054c5e80490026013410981a100d100b6010802480270fd4af783fb0042005403280050016004c00783211b3e62f40d681af0089008ea90930480430084008c3c9002100862ef80652bde1fbc712800b001e02f43928021001e1d8c2ef80bd0b124cc467f40218046002c00787632c861b9a00ad44d0023003c005c02100220914005806d0022079c008802102ca06f43b9800b005a06d40e4802f035211dcbcd8941127e237400a872d289a03340558117037606dc228857d06ed005600881a9037a00840b28791002a070400582bb30d6030c0338034805f004401681b5002a002c071402d802200840b281bd0ee602ec00a800b0afe00b449f88b711ba114408b944d1b3e072425181690a121534030842b015206a2016c00b009a004401081651116188c0d486d7259e1cb2010c00b00ed005600580770022014412240118022005456b8021022e01445928a0b151d0086005942700da010200acf8d001601dc5948011801601b4010400b801600c400a87c701761e6401780870ec600443de817b06460c94016818b00a900b6043800b006200543b1801102f60c8c19282e50f32010c3de87c7017600bc39685a702662b5c361876d09ca035c13a8557164100460058031002a1df4016802f0d4e021c3b194610e5a010c3a6817b062e0df443a83b1077601e408d400b8016005404383c90fde4ab404980b503be0ff4a8a83870291002e01786a7010e02d42e7805b0d9201bc01680050b12182c24c84d500160e9c33f8d290022602c77e85c50596011c1d8808502e1002e05a858900b6021c037802d0d9200bc00587b1006e01ac095406f816a021c2e780050b12182c1e4872501264ab43f7873907fa1a7c7f184fd0191016e05a85cf005e1a9c043806f169e2b9400285890c1651341e484d50e5a144c3d28b44805f00bc02d87c70489016e038816501421cb40178015005a54b42ec805a814300bcbd4801480e31ea405a402f805e00c40b280a3014203b411280b503ce01c43b381c9014a135402385c328ce06d2052c087006205941e4802f016a57bc03886e31c4a17443f7830f2e6100be043803102ca0f2419081a903ce1d9c05297f90d4a00bc06140a58b8a0722051d427010d0286a26808780020144051811701423efc4969245014a1cb405992f7010e02943968117014602847df85f9126902ce052872d022e028c0508fbf126a237c000803112c22a72052c117014602847df892d119224cc46e893511be1d5411280010062029454e80b5169e3a9459e80b716522c2c36580b915ca1db405940b988ee00049c3840b16365754c5c40b7a59e0fcc04940a58d92045c05180a11f7e24cc46e893511be1d541128001006202943b382cb016a16cc0ef9798816716cc0188afb000a5e62052c0a1014a045c0518fbf125a491402081df09322c9498797f52f3616cc09780b3160d029608b80a31f7e24b4922800103de0c04592979b160d028608b81c103ce02dc08b81e7000200c40b28071044a029413c80a107e6202caab81bd2e16249446f8407099a02fc26a84e8814b045c000803102ca1cb44d781bc8147000408b80a300a20f0408d40a3800200c402880eb0d921e4408b81e700e207043b38751014a06d405180c30c1e27ec0fa932d128226d45b288e70f5e))) (q (ReplayFast.packedGroup 4 0x104428a87c709fa13ac281938700320fcc01b82e113c2006c04885ff11720ba45f0401b9d32067c6fa4019831e545200bc007000200242c485cf002a06ac30596030ec6502407f861b091603c42cd40078012005400093870b12173c0d5860b09d613f436286950d221a1426a96030ec6502423484110a2a06dc0a981690f8e506c064800725563b7cae2876501060c0c0a7802905b60ec45008219002e0164203890712064b2c922891725ae60845784017940217fc45c80630de2241c48292cb10f65e1cc248af0800f002400a96030d2a506c00085890ec650242e781ab0c1612349c384fd0a2a140c362869109aa1f1c2b7800708320d2ca8a95e305ce280403f809b0dea03d450a89050fba078200ac00103be173c2c4860b09d6013a004c00103be00240fb80150d2d0026000805d000a00240db858900450026000805d002e002400c808909c6592c04e4019802e000402e804103ed005e135801100021a5cb2584e302d20e24135805d001e0fcc7c7803707de03ec32782c3013a103c03d8095048e02c4401886305e2005c16d880b0536222200bc0010f8e285400d83d50e9a053418e8230802b000402e80408013008400040058bbe0a3a000c01507ea02d40218015000a005400e83fb07f202d40188001065a00b43d48019011a) (q (ReplayFast.packedGroup 3 0x44003817d006603c200ac51306421d8c3cd85552c7610840aa4005801a001405e803b015d00360068011001e0fe4222400d8022001c0009599284e0fe40064011800201b403b80c08013000403e4007800201dc002800f1b3e0302002c06d0003002400a800f069a0d241a987630002001402e8017000e1624a0481232956049434c860b091a130c04b810300ea0fcc01b801104ba07143d382d705b21a3a00bc1df0001005600081df00020174003800f0ec60004002822f0b125024246860a800f00043e385df017a001c00080090b1200540d59603036e005c3cd89790e821a743cd80010b9e182c26a87632812) (ReplayFast.packedGroup 1 0x5800f00220c843b1800d000e0004026806500260f24001800902fe05f407895ef07fa506c00c81cd0d3e034c00280152662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41293 : (runProg 6 (evenMask 217) (s41293,get4 s41293 0) p41293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h52 h64 h78 h79 h91 h95 h96 h102 h106 h109 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z6894,(R u1 Z4 1)⟩,⟨Z895,(R Z4365 u91 91),Z7692,Z895⟩,⟨(R u1 Z1663 1),(R Z5265 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2490 128),Z6010,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3595,Z7089,(R u1 Z186 1)⟩,⟨Z1070,Z4732,Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z5402,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z6270,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3823,Z7302,(R u65 Z421 65)⟩,⟨(R u96 Z1213 96),(R Z4853 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2073,(R Z5562 u109 109),Z2073,Z2073⟩,⟨Z2895,Z6482,Z2895,Z2895⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4034 u78 78),(R Z7472 u52 52),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1415 u32 32),(R Z5100 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2250,Z5816,Z2250,Z2250⟩,⟨(R (R Z3050 u91 91) u124 124),Z6731,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,Z6941,(R u65 Z29 65)⟩,⟨Z938,Z4420,(R Z7757 u52 52),Z938⟩,⟨(R u106 Z1746 106),Z5293,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2579,Z6080,Z2579,Z2579⟩⟩,⟨⟨(R Z251 u38 38),Z3645,Z7131,(R Z251 u38 38)⟩,⟨Z1114,(R (R Z4769 u78 78) u91 91),Z1114,Z1114⟩,⟨Z1979,(R Z5455 u91 91),Z1979,Z1979⟩,⟨(R u117 Z2752 117),Z6310,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3860,Z7357,(R u106 Z470 106)⟩,⟨(R u121 Z1268 121),(R (R Z4878 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2166 106),(R Z5584 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),(R Z6534 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4130 u91 91),Z7516,(R u46 Z668 46)⟩,⟨Z1473,Z5163,Z1473,Z1473⟩,⟨Z2310,(R Z5833 u109 109),Z2310,Z2310⟩,⟨(R Z3180 u64 64),Z6768,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3500,Z6995,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4622 u109 109),(R Z7840 u52 52),(R u4 Z978 4)⟩,⟨Z1802,(R Z5316 u91 91),Z1802,Z1802⟩,⟨(R Z2637 u52 52),Z6158,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u79 Z322 79),Z3727,Z7191,(R u79 Z322 79)⟩,⟨Z1135,(R (R Z4791 u78 78) u109 109),Z1135,Z1135⟩,⟨Z2018,(R (R (R Z5485 u91 91) u109 109) u124 124),Z2018,Z2018⟩,⟨(R u117 Z2788 117),Z6362,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,(R Z7414 u95 95),(R u4 Z551 4)⟩,⟨Z1313,(R (R Z4895 u78 78) u124 124),Z1313,Z1313⟩,⟨Z2194,(R Z5730 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2941 121),(R Z6578 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4210,Z7582,(R u79 Z753 79)⟩,⟨Z1518,Z5185,Z1518,Z1518⟩,⟨Z2412,Z5856,Z2412,Z2412⟩,⟨(R u128 Z3293 128),Z6798,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,Z7057,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4671,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5383,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,Z6212,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z366 68),Z3758,Z7242,(R u68 Z366 68)⟩,⟨(R Z1179 u95 95),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2052 u38 38),(R (R Z5506 u91 91) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2843 117),Z6428,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3994 u78 78),(R Z7442 u52 52),(R u68 Z589 68)⟩,⟨Z1340,Z5072,Z1340,Z1340⟩,⟨Z2225,(R Z5791 u109 109),Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z6662,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4286,(R Z7643 u95 95),(R u1 Z814 1)⟩,⟨Z1568,(R Z5216 u91 91),Z1568,Z1568⟩,⟨(R u46 Z2455 46),Z5958,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3339,Z6842,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,Z6910,(R u1 Z13 1)⟩,⟨Z903,Z4380,(R Z7700 u95 95),Z903⟩,⟨(R u65 Z1689 65),Z5278,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2500 128),Z6030,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3609,(R Z7105 u52 52),(R u65 Z206 65)⟩,⟨Z1088,(R Z4754 u78 78),Z1088,Z1088⟩,⟨(R u102 Z1957 102),Z5411,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2739 117),Z6284,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3829,(R Z7318 u52 52),(R u65 Z428 65)⟩,⟨Z1221,(R Z4857 u78 78),Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z5566,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z6494,Z2901,Z2901⟩⟩,⟨⟨(R u46 Z656 46),(R Z4041 u78 78),Z7480,(R u46 Z656 46)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5108,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u106 Z2269 106),(R (R Z5820 u109 109) u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3076 u52 52),Z6736,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R Z6957 u52 52),(R u65 Z33 65)⟩,⟨Z944,Z4526,(R Z7784 u95 95),Z944⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5300 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2585,Z6106,Z2585,Z2585⟩⟩,⟨⟨(R u102 Z264 102),Z3684,(R Z7138 u95 95),(R u102 Z264 102)⟩,⟨Z1120,(R (R Z4776 u78 78) u109 109),Z1120,Z1120⟩,⟨Z1995,(R Z5462 u91 91),Z1995,Z1995⟩,⟨(R u53 Z2757 53),Z6322,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,Z3866,(R (R Z7368 u52 52) u95 95),Z493⟩,⟨(R u121 Z1280 121),(R (R Z4882 u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2178 106),Z5718,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),Z6542,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z672 46),Z4162,Z7526,(R u46 Z672 46)⟩,⟨(R Z1496 u95 95),(R Z5168 u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 Z2352 46),(R Z5837 u109 109),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3211,(R Z6777 u52 52),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,(R Z7004 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4640 u109 109) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,(R Z5326 u91 91),Z1813,Z1813⟩,⟨Z2647,Z6172,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z335 4),Z3733,Z7204,(R u4 Z335 4)⟩,⟨Z1146,(R Z4795 u78 78),Z1146,Z1146⟩,⟨Z2024,(R Z5489 u91 91),Z2024,Z2024⟩,⟨(R u53 Z2808 53),Z6382,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3979 u78 78),(R Z7421 u52 52),(R u4 Z560 4)⟩,⟨Z1320,(R Z4899 u78 78),Z1320,Z1320⟩,⟨Z2200,Z5736,Z2200,Z2200⟩,⟨(R u121 Z2945 121),(R Z6589 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4230,(R Z7599 u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 Z1527 96),(R Z5190 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2423 u15 15),Z5862,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6809 u95 95),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3568,Z7068,(R u68 Z166 68)⟩,⟨(R u53 Z1039 53),Z4686,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z6226 u52 52),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z373 68),Z3776,Z7251,(R u68 Z373 68)⟩,⟨Z1186,(R Z4817 u78 78),Z1186,Z1186⟩,⟨(R u102 Z2057 102),Z5535,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2847 117),(R Z6442 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z599,(R Z4008 u78 78),Z7450,Z599⟩,⟨Z1347,(R Z5080 u109 109),Z1347,Z1347⟩,⟨Z2232,(R Z5795 u109 109),Z2232,Z2232⟩,⟨(R u57 Z3001 57),Z6680,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4296,Z7647,(R u65 Z845 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5224,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2461,Z5969,Z2461,Z2461⟩,⟨Z3353,(R Z6851 u95 95),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3420,(R Z6923 u95 95),(R u1 Z17 1)⟩,⟨Z913,Z4394,(R Z7730 u52 52),Z913⟩,⟨Z1712,(R Z5285 u109 109),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6050,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3632,Z7111,(R u65 Z213 65)⟩,⟨Z1100,(R Z4761 u78 78),Z1100,Z1100⟩,⟨(R u102 Z1969 102),(R Z5416 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2743 117),Z6294,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,Z3835,Z7333,Z440⟩,⟨(R u96 Z1226 96),(R Z4870 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2102 57),Z5570,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2905 128),Z6510,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z660,(R Z4045 u78 78),Z7501,Z660⟩,⟨Z1453,Z5114,Z1453,Z1453⟩,⟨(R u106 Z2279 106),(R (R Z5825 u109 109) u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6745,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3477,Z6972,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),Z4548,Z7797,(R Z964 u91 91)⟩,⟨Z1773,Z5305,Z1773,Z1773⟩,⟨Z2602,Z6118,Z2602,Z2602⟩⟩,⟨⟨(R Z302 u15 15),Z3694,(R Z7150 u52 52),(R Z302 u15 15)⟩,⟨Z1124,(R Z4780 u78 78),Z1124,Z1124⟩,⟨Z2008,(R Z5476 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2780 117),Z6337,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3875,Z7399,(R Z518 u15 15)⟩,⟨Z1290,(R (R Z4886 u78 78) u124 124),Z1290,Z1290⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5722 u124 124),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2933 121),Z6549,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4182,(R (R Z7537 u52 52) u95 95),(R u79 Z736 79)⟩,⟨Z1500,Z5172,Z1500,Z1500⟩,⟨(R u46 (R (R Z2374 u38 38) u42 42) 46),Z5845,(R u46 (R (R Z2374 u38 38) u42 42) 46),(R u46 (R (R Z2374 u38 38) u42 42) 46)⟩,⟨(R Z3233 u64 64),(R Z6784 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3536,Z7013,(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z4645 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,Z5338,Z1817,Z1817⟩,⟨Z2660,Z6186,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3739,Z7220,(R u4 Z345 4)⟩,⟨Z1158,(R (R Z4799 u78 78) u91 91),Z1158,Z1158⟩,⟨Z2028,(R Z5493 u91 91),Z2028,Z2028⟩,⟨(R u53 Z2818 53),Z6402,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3985 u78 78),Z7427,(R u4 Z566 4)⟩,⟨Z1329,(R Z4903 u78 78),Z1329,Z1329⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨(R u57 Z2950 57),(R Z6622 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4250,Z7618,(R Z780 u15 15)⟩,⟨Z1535,Z5194,Z1535,Z1535⟩,⟨(R u79 Z2436 79),Z5868,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3317,(R Z6820 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3579,(R Z7073 u95 95),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),Z4702,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z5393 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z6242,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z384,Z3786,(R Z7259 u95 95),Z384⟩,⟨(R Z1203 u32 32),(R Z4821 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2061,Z5552,Z2061,Z2061⟩,⟨(R (R Z2880 u52 52) u64 64),Z6454,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z618,(R Z4021 u78 78),(R Z7456 u95 95),Z618⟩,⟨Z1364,(R Z5085 u124 124),Z1364,Z1364⟩,⟨Z2236,Z5807,Z2236,Z2236⟩,⟨(R u57 Z3011 57),Z6716,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z859,Z4308,(R Z7657 u95 95),Z859⟩,⟨(R u96 Z1646 96),Z5229,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 Z2469 46),Z5978,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3372,(R Z6872 u52 52),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R Z6937 u95 95),(R u65 Z24 65)⟩,⟨Z917,(R Z4410 u124 124),(R (R Z7739 u52 52) u95 95),Z917⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5289 u109 109) u124 124),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3639,(R Z7119 u95 95),Z225⟩,⟨Z1105,(R (R Z4765 u78 78) u124 124),Z1105,Z1105⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5427 u91 91),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2748 117),Z6304,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3841,(R Z7344 u95 95),(R Z464 u42 42)⟩,⟨(R u57 Z1239 57),(R Z4874 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5576,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2917 57),Z6522,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z664,Z4122,Z7509,Z664⟩,⟨Z1469,(R Z5157 u109 109),Z1469,Z1469⟩,⟨(R u46 Z2297 46),(R (R Z5829 u109 109) u124 124),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6753,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,(R Z6983 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),Z4617,(R Z7806 u52 52),(R Z969 u91 91)⟩,⟨Z1789,(R Z5310 u124 124),Z1789,Z1789⟩,⟨Z2611,Z6130,Z2611,Z2611⟩⟩,⟨⟨(R Z307 u15 15),Z3721,(R Z7161 u52 52),(R Z307 u15 15)⟩,⟨Z1128,(R (R Z4784 u78 78) u91 91),Z1128,Z1128⟩,⟨Z2012,(R (R Z5481 u91 91) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2784 117),(R Z6344 u52 52),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3880,Z7404,(R u79 Z532 79)⟩,⟨Z1305,(R (R Z4891 u78 78) u124 124),Z1305,Z1305⟩,⟨Z2189,(R Z5726 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z6560,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4192,Z7575,(R u79 Z744 79)⟩,⟨Z1508,(R Z5180 u124 124),Z1508,Z1508⟩,⟨Z2404,(R Z5850 u124 124),Z2404,Z2404⟩,⟨(R u128 Z3242 128),(R Z6791 u52 52),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3543,Z7042,(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),Z4652,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R Z5370 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,Z6196,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z352 4),Z3749,(R Z7229 u95 95),(R u4 Z352 4)⟩,⟨Z1174,(R (R Z4806 u78 78) u91 91),Z1174,Z1174⟩,⟨Z2038,(R Z5501 u91 91),Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R Z6414 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3989 u78 78) u91 91),(R Z7432 u52 52),(R u68 Z581 68)⟩,⟨Z1336,(R Z5065 u109 109),Z1336,Z1336⟩,⟨Z2221,(R Z5750 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2977 121),Z6642,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4270,(R Z7634 u95 95),(R Z784 u32 32)⟩,⟨Z1544,Z5207,Z1544,Z1544⟩,⟨(R u79 Z2446 79),(R Z5872 u124 124),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3325,(R Z6827 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3589,Z7083,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4718,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5397,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),Z6253,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R Z7290 u52 52),(R u1 Z398 1)⟩,⟨Z1209,(R Z4825 u78 78),Z1209,Z1209⟩,⟨(R u102 Z2068 102),Z5558,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6466,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4026 u78 78),Z7462,(R Z622 u15 15)⟩,⟨Z1398,(R (R Z5094 u91 91) u109 109),Z1398,Z1398⟩,⟨Z2240,Z5812,Z2240,Z2240⟩,⟨(R u57 Z3015 57),Z6721,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z887,(R Z4346 u91 91),(R Z7676 u52 52),Z887⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5234,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2486 128),Z5989,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,Z6903,(R u1 Z5 1)⟩,⟨Z897,(R Z4366 u91 91),Z7694,Z897⟩,⟨(R u1 Z1666 1),Z5266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2497 128),Z6018,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u1 Z192 1),Z3596,(R Z7093 u52 52),(R u1 Z192 1)⟩,⟨Z1076,(R Z4751 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5404,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6272,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3826,Z7304,(R u65 Z422 65)⟩,⟨(R u96 Z1216 96),(R Z4854 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2076,(R (R Z5563 u109 109) u124 124),Z2076,Z2076⟩,⟨(R u128 Z2896 128),Z6484,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z653,(R Z4036 u78 78),Z7474,Z653⟩,⟨(R Z1420 u32 32),(R Z5101 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2252,(R Z5817 u109 109),Z2252,Z2252⟩,⟨(R (R Z3073 u52 52) u64 64),Z6732,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,Z6943,(R u65 Z30 65)⟩,⟨Z940,Z4520,Z7760,Z940⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5294,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2580,Z6082,Z2580,Z2580⟩⟩,⟨⟨(R Z253 u38 38),Z3647,Z7132,(R Z253 u38 38)⟩,⟨Z1115,(R Z4770 u78 78),Z1115,Z1115⟩,⟨Z1982,(R (R Z5456 u91 91) u109 109),Z1982,Z1982⟩,⟨Z2753,(R Z6313 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u106 Z476 106),Z3861,Z7359,(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),(R (R Z4879 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2171 106),(R Z5585 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2926 57),(R Z6536 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z669,Z4134,(R Z7520 u52 52),Z669⟩,⟨Z1479,Z5164,Z1479,Z1479⟩,⟨Z2313,(R Z5834 u109 109),Z2313,Z2313⟩,⟨(R u128 Z3197 128),Z6769,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3501,Z6996,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z4623 u109 109),(R Z7846 u52 52),(R u4 Z982 4)⟩,⟨Z1803,(R (R Z5319 u91 91) u109 109),Z1803,Z1803⟩,⟨Z2639,Z6160,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z327 79),Z3729,Z7195,(R u79 Z327 79)⟩,⟨Z1137,(R Z4792 u78 78),Z1137,Z1137⟩,⟨Z2021,(R (R Z5486 u91 91) u109 109),Z2021,Z2021⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6366 u95 95),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,Z7416,(R u4 Z554 4)⟩,⟨Z1316,(R Z4896 u78 78),Z1316,Z1316⟩,⟨Z2195,(R Z5731 u109 109),Z2195,Z2195⟩,⟨(R u121 Z2942 121),(R Z6580 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4225,(R Z7586 u52 52),(R (R u79 Z754 79) u95 95)⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨Z2413,Z5858,Z2413,Z2413⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6801,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,Z7058,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z5386,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,Z6214,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z367 68),Z3762,Z7245,(R u68 Z367 68)⟩,⟨(R Z1180 u95 95),(R (R Z4811 u78 78) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2053 u38 38),(R (R Z5507 u91 91) u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2844 117),Z6430,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3995 u78 78),(R Z7444 u95 95),(R u68 Z590 68)⟩,⟨Z1342,Z5074,Z1342,Z1342⟩,⟨Z2226,(R Z5792 u109 109),Z2226,Z2226⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6664,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z833,Z4290,Z7644,Z833⟩,⟨Z1571,(R (R Z5219 u91 91) u124 124),Z1571,Z1571⟩,⟨(R u46 Z2456 46),Z5962,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3341,Z6843,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z6914,(R u1 Z14 1)⟩,⟨Z905,Z4388,(R Z7702 u95 95),Z905⟩,⟨(R u65 Z1698 65),Z5281,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u110 110),Z6034,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z207 65),Z3611,Z7107,(R u65 Z207 65)⟩,⟨Z1090,(R Z4757 u78 78),Z1090,Z1090⟩,⟨(R u102 Z1962 102),Z5413,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2740 117),(R Z6286 u52 52),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3830,Z7320,(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),(R Z4858 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2097 57),Z5567,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z2902 128),Z6496,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z657,(R Z4042 u78 78),(R Z7481 u52 52),Z657⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨(R u106 Z2270 106),(R Z5821 u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3077 u52 52) u64 64),Z6737,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z6961,(R u65 Z34 65)⟩,⟨Z947,Z4528,(R (R Z7785 u52 52) u95 95),Z947⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨Z2599,Z6109,Z2599,Z2599⟩⟩,⟨⟨(R u102 Z270 102),Z3689,(R Z7139 u95 95),(R u102 Z270 102)⟩,⟨Z1121,(R Z4777 u78 78),Z1121,Z1121⟩,⟨Z1998,(R Z5463 u91 91),Z1998,Z1998⟩,⟨(R u53 Z2758 53),Z6326,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3868,(R Z7386 u52 52),(R Z514 u15 15)⟩,⟨(R Z1282 u91 91),(R Z4883 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2182 106),Z5719,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),Z6545,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4166,Z7528,(R u79 Z732 79)⟩,⟨(R Z1497 u95 95),(R (R Z5169 u109 109) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2358 46),Z5841,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3230,Z6781,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,(R Z7006 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4641 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R Z5332 u109 109),Z1814,Z1814⟩,⟨Z2648,Z6174,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3735,Z7205,(R u4 Z339 4)⟩,⟨Z1148,(R (R Z4796 u78 78) u124 124),Z1148,Z1148⟩,⟨Z2025,(R Z5490 u91 91),Z2025,Z2025⟩,⟨(R u53 Z2809 53),Z6390,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3980 u78 78),Z7423,(R u4 Z561 4)⟩,⟨Z1322,(R Z4900 u78 78),Z1322,Z1322⟩,⟨Z2207,Z5737,Z2207,Z2207⟩,⟨Z2946,(R Z6590 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z758,Z4238,(R Z7600 u95 95),Z758⟩,⟨(R u96 Z1528 96),(R Z5191 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2425 u15 15),Z5864,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6815,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,Z7070,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),Z4688,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z5390 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z6234,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3778,Z7252,(R u68 Z377 68)⟩,⟨Z1192,(R (R Z4818 u78 78) u109 109),Z1192,Z1192⟩,⟨(R u102 Z2058 102),Z5540,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2848 117),Z6449,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z605,(R Z4016 u78 78),(R Z7451 u52 52),Z605⟩,⟨Z1349,Z5081,Z1349,Z1349⟩,⟨Z2233,Z5800,Z2233,Z2233⟩,⟨(R u57 Z3002 57),(R Z6682 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4298,Z7649,(R u65 Z849 65)⟩,⟨(R u96 Z1643 96),Z5226,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2463,Z5970,Z2463,Z2463⟩,⟨Z3355,(R Z6853 u95 95),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z6929,(R u1 Z18 1)⟩,⟨Z914,Z4396,(R Z7735 u95 95),Z914⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5286 u109 109),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6054,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3633,Z7112,(R u65 Z214 65)⟩,⟨Z1101,(R Z4762 u78 78),Z1101,Z1101⟩,⟨(R (R u102 Z1971 102) u110 110),Z5417,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2744 117),Z6298,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z452,Z3837,(R Z7334 u95 95),Z452⟩,⟨(R u96 Z1228 96),(R Z4871 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2105 u42 42),Z5571,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2908,Z6512,Z2908,Z2908⟩⟩,⟨⟨(R u46 Z661 46),(R Z4046 u78 78),Z7502,(R u46 Z661 46)⟩,⟨Z1455,(R Z5140 u109 109),Z1455,Z1455⟩,⟨(R u106 Z2281 106),(R Z5826 u109 109),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6746 u52 52),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z6976,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,Z4549,Z7800,Z966⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨Z2607,Z6122,Z2607,Z2607⟩⟩,⟨⟨(R Z303 u15 15),Z3696,Z7152,(R Z303 u15 15)⟩,⟨Z1125,(R (R Z4781 u78 78) u124 124),Z1125,Z1125⟩,⟨Z2009,(R Z5477 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2781 117),Z6338,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z520 79),Z3876,Z7400,(R u79 Z520 79)⟩,⟨Z1299,(R Z4887 u78 78),Z1299,Z1299⟩,⟨(R u106 Z2186 106),Z5723,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2934 121),Z6552,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4184,(R Z7555 u52 52),(R u79 Z738 79)⟩,⟨Z1505,(R Z5175 u124 124),Z1505,Z1505⟩,⟨Z2401,(R Z5847 u124 124),Z2401,Z2401⟩,⟨(R Z3234 u64 64),Z6787,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3538,Z7022,(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4646 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z5339,Z1818,Z1818⟩,⟨Z2661,Z6190,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3741,Z7221,(R u4 Z346 4)⟩,⟨Z1161,(R (R Z4802 u78 78) u91 91),Z1161,Z1161⟩,⟨Z2029,(R Z5497 u91 91),Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z6406,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3986 u78 78),Z7428,(R u68 Z574 68)⟩,⟨Z1331,(R Z5058 u91 91),Z1331,Z1331⟩,⟨Z2216,Z5746,Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z6630,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4252,(R Z7621 u52 52),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1537 96),(R Z5200 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u79 Z2437 79),(R Z5869 u124 124),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3581,Z7075,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),Z4706,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R (R Z5394 u109 109) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6246,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3787,(R Z7262 u95 95),Z387⟩,⟨(R Z1206 u32 32),(R Z4822 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2065,Z5555,Z2065,Z2065⟩,⟨(R (R Z2881 u52 52) u64 64),Z6455,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z619,(R Z4023 u78 78),(R Z7458 u95 95),Z619⟩,⟨Z1367,Z5086,Z1367,Z1367⟩,⟨Z2237,(R Z5808 u124 124),Z2237,Z2237⟩,⟨(R u57 Z3012 57),Z6717,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z864,Z4310,Z7664,Z864⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5231,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2472,Z5982,Z2472,Z2472⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,Z6938,(R u65 Z25 65)⟩,⟨Z922,(R Z4412 u124 124),(R Z7752 u52 52),Z922⟩,⟨(R u102 Z1739 102),(R Z5290 u109 109),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6066 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3641,Z7122,Z228⟩,⟨Z1107,(R Z4766 u78 78),Z1107,Z1107⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5428 u91 91) u124 124),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2749 117),Z6305,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z465 u42 42),Z3854,Z7350,(R Z465 u42 42)⟩,⟨(R u57 Z1242 57),(R Z4875 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6524,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4124,(R Z7510 u52 52),(R u46 Z665 46)⟩,⟨Z1470,Z5160,Z1470,Z1470⟩,⟨(R u46 Z2299 46),(R Z5830 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6761,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z6989,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z4618,(R Z7821 u52 52),Z970⟩,⟨Z1791,(R Z5311 u124 124),Z1791,Z1791⟩,⟨Z2613,(R Z6134 u95 95),Z2613,Z2613⟩⟩,⟨⟨(R u79 Z315 79),Z3722,Z7164,(R u79 Z315 79)⟩,⟨Z1129,(R Z4785 u78 78),Z1129,Z1129⟩,⟨Z2013,(R (R Z5482 u91 91) u109 109),Z2013,Z2013⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6350,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3881,(R Z7409 u52 52),(R Z543 u91 91)⟩,⟨Z1310,(R Z4892 u78 78),Z1310,Z1310⟩,⟨Z2190,(R Z5727 u109 109),Z2190,Z2190⟩,⟨(R u121 Z2938 121),(R Z6561 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4194 u91 91),(R Z7576 u52 52),(R u79 Z746 79)⟩,⟨Z1509,Z5181,Z1509,Z1509⟩,⟨Z2406,(R Z5851 u124 124),Z2406,Z2406⟩,⟨(R u128 Z3243 128),Z6794,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,Z7043,(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),Z4666,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z5371,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2695,(R Z6198 u95 95),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z353 4),Z3754,Z7230,(R u4 Z353 4)⟩,⟨(R Z1176 u95 95),(R (R Z4807 u78 78) u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2040,(R Z5502 u91 91),Z2040,Z2040⟩,⟨(R u117 Z2833 117),Z6418,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3991 u78 78) u91 91),Z7434,(R u68 Z583 68)⟩,⟨Z1337,Z5066,Z1337,Z1337⟩,⟨Z2222,(R Z5751 u124 124),Z2222,Z2222⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6646 u52 52),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4272,Z7637,(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1551 u78 78),(R Z5213 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u79 Z2447 79),Z5903,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3327,Z6836,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z175,Z3591,Z7084,Z175⟩,⟨(R u117 Z1065 117),(R Z4722 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5398,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2729 53),Z6254,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3803,Z7296,(R u1 Z405 1)⟩,⟨(R u96 Z1210 96),(R Z4850 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u102 Z2070 102),(R Z5559 u109 109),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u128 Z2890 128),Z6470,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4027 u78 78),(R Z7466 u52 52),(R Z623 u15 15)⟩,⟨Z1403,(R Z5095 u91 91),Z1403,Z1403⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨(R u121 Z3036 121),(R Z6722 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z888,(R Z4354 u91 91),Z7679,Z888⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5260 u109 109),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2487,Z5990,Z2487,Z2487⟩,⟨Z3382,Z6891,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,Z6904,(R u1 Z7 1)⟩,⟨Z899,(R Z4367 u91 91),(R Z7695 u52 52),Z899⟩,⟨(R u1 Z1668 1),Z5267,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2498,Z6020,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z193 1),Z3603,Z7097,(R u1 Z193 1)⟩,⟨Z1077,(R Z4752 u78 78),Z1077,Z1077⟩,⟨(R u102 Z1951 102),Z5406,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2737 117),Z6274,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3827,(R Z7305 u52 52),(R u65 Z424 65)⟩,⟨(R u96 Z1217 96),(R Z4855 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2081,(R Z5564 u109 109),Z2081,Z2081⟩,⟨(R u128 Z2899 128),(R Z6486 u52 52),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z654,(R (R Z4038 u78 78) u124 124),Z7476,Z654⟩,⟨(R u96 Z1431 96),Z5104,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2264 u42 42),(R Z5818 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3074 u52 52) u64 64),Z6733,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R Z6944 u52 52),(R u65 Z31 65)⟩,⟨Z941,(R Z4522 u109 109),(R Z7761 u52 52),Z941⟩,⟨(R u102 Z1750 102),Z5296,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2581 u52 52),(R Z6094 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z254 u38 38),Z3651,Z7134,(R Z254 u38 38)⟩,⟨Z1116,(R Z4773 u78 78),Z1116,Z1116⟩,⟨Z1984,(R Z5457 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2754 53),(R Z6314 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3862,(R Z7360 u52 52),(R u106 Z482 106)⟩,⟨(R u121 Z1271 121),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2176 106),Z5586,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),Z6537,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4158 u109 109),(R Z7522 u95 95),(R u46 Z670 46)⟩,⟨Z1481,(R Z5165 u109 109),Z1481,Z1481⟩,⟨Z2321,(R (R Z5835 u109 109) u124 124),Z2321,Z2321⟩,⟨(R u128 Z3199 128),Z6774,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3503,Z6998,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z4624 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z5320 u91 91),Z1805,Z1805⟩,⟨Z2645,(R Z6162 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z330,Z3730,Z7197,Z330⟩,⟨Z1138,(R Z4793 u78 78),Z1138,Z1138⟩,⟨Z2022,(R (R Z5487 u91 91) u109 109),Z2022,Z2022⟩,⟨Z2806,Z6374,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),Z3886,Z7417,(R u4 Z555 4)⟩,⟨Z1317,(R Z4897 u78 78),Z1317,Z1317⟩,⟨Z2196,Z5733,Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R Z6582 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4226,(R Z7588 u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1520,Z5188,Z1520,Z1520⟩,⟨Z2415,Z5859,Z2415,Z2415⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6803,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3564,Z7065,(R u68 Z164 68)⟩,⟨(R u53 Z1036 53),Z4678,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),(R Z5387 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),Z6222,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3763,(R Z7246 u52 52),(R u68 Z371 68)⟩,⟨(R Z1181 u95 95),(R (R Z4812 u78 78) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2054 u38 38),(R Z5508 u91 91),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u117 Z2845 117),Z6438,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3996 u78 78),Z7447,(R u68 Z592 68)⟩,⟨Z1343,Z5077,Z1343,Z1343⟩,⟨Z2228,(R (R Z5793 u109 109) u124 124),Z2228,Z2228⟩,⟨Z2999,(R Z6666 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),Z4292,Z7645,(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5220 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u46 Z2458 46),Z5966,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3351,Z6845,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z6919,(R u1 Z15 1)⟩,⟨Z908,(R Z4390 u109 109),(R (R Z7703 u52 52) u95 95),Z908⟩,⟨(R u65 Z1700 65),(R Z5282 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6042,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),Z3613,Z7108,(R u65 Z208 65)⟩,⟨Z1093,(R Z4759 u78 78),Z1093,Z1093⟩,⟨(R u102 Z1963 102),Z5414,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2741 117),(R Z6288 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3832,(R Z7323 u95 95),(R u65 Z431 65)⟩,⟨(R u96 Z1223 96),(R (R Z4868 u78 78) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2099 57),Z5568,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 Z2903 128),(R Z6498 u95 95),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z658,(R Z4043 u78 78),(R Z7486 u52 52),Z658⟩,⟨Z1449,Z5111,Z1449,Z1449⟩,⟨(R u106 Z2272 106),(R Z5822 u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3078 u52 52) u64 64),Z6738,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3473,Z6964,(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,Z4530,(R Z7788 u95 95),Z950⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨Z2600,Z6110,Z2600,Z2600⟩⟩,⟨⟨(R Z275 u78 78),Z3691,(R Z7142 u95 95),(R Z275 u78 78)⟩,⟨Z1122,(R Z4778 u78 78),Z1122,Z1122⟩,⟨Z2004,(R (R Z5473 u91 91) u109 109),Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z6328,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3873,Z7389,(R Z515 u15 15)⟩,⟨Z1288,(R Z4884 u78 78),Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u110 110),Z5720,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2931 121),Z6546,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4174,(R Z7529 u52 52),(R u79 Z733 79)⟩,⟨Z1498,(R Z5170 u109 109),Z1498,Z1498⟩,⟨(R u46 Z2364 46),Z5842,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3231,Z6782,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3531,Z7009,(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),(R Z4643 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z5333,Z1815,Z1815⟩,⟨Z2649,Z6178,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3737,(R Z7213 u52 52),(R u4 Z340 4)⟩,⟨Z1151,(R Z4797 u78 78),Z1151,Z1151⟩,⟨Z2026,(R (R Z5491 u91 91) u124 124),Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z6392,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3982 u78 78),Z7424,(R u4 Z563 4)⟩,⟨Z1326,(R (R Z4901 u78 78) u124 124),Z1326,Z1326⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨(R u57 Z2947 57),(R Z6592 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z771,(R Z4242 u124 124),(R Z7602 u95 95),Z771⟩,⟨(R u96 Z1530 96),Z5192,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2432,Z5865,Z2432,Z2432⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6818,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,Z7071,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),Z4690,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z5391 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),Z6236,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3780,Z7254,(R u68 Z378 68)⟩,⟨Z1195,(R Z4819 u78 78),Z1195,Z1195⟩,⟨(R u102 Z2059 102),Z5541,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2857,Z6450,Z2857,Z2857⟩⟩,⟨⟨Z607,(R (R Z4018 u78 78) u109 109),(R Z7454 u95 95),Z607⟩,⟨Z1358,Z5083,Z1358,Z1358⟩,⟨Z2234,Z5801,Z2234,Z2234⟩,⟨(R u57 Z3003 57),(R Z6702 u52 52),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4302 u124 124),(R Z7650 u52 52),(R u65 Z851 65)⟩,⟨(R u96 Z1644 96),(R Z5227 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 Z2465 46),Z5972,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3357,(R (R Z6854 u52 52) u95 95),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z6933,(R u65 Z21 65)⟩,⟨Z915,Z4398,(R Z7736 u95 95),Z915⟩,⟨(R Z1736 u42 42),(R Z5287 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6058,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3635,(R Z7116 u52 52),(R u65 Z218 65)⟩,⟨Z1103,(R Z4763 u78 78),Z1103,Z1103⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5423 u91 91) u109 109),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2745 117),Z6301,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z461,Z3839,Z7340,Z461⟩,⟨Z1231,(R Z4872 u78 78),Z1231,Z1231⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5573,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2914 57),Z6514,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4047 u78 78),Z7506,(R u46 Z662 46)⟩,⟨Z1459,(R Z5145 u124 124),Z1459,Z1459⟩,⟨(R Z2293 u124 124),(R Z5827 u109 109),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6749,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,Z6977,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),Z4551,(R Z7801 u52 52),(R Z967 u91 91)⟩,⟨Z1787,Z5308,Z1787,Z1787⟩,⟨Z2608,Z6126,Z2608,Z2608⟩⟩,⟨⟨Z304,Z3701,Z7155,Z304⟩,⟨Z1126,(R Z4782 u78 78),Z1126,Z1126⟩,⟨Z2010,(R (R Z5478 u91 91) u124 124),Z2010,Z2010⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6340,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z523,Z3877,Z7401,Z523⟩,⟨Z1300,(R Z4888 u78 78),Z1300,Z1300⟩,⟨(R (R u106 Z2187 106) u110 110),Z5724,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2935 121),Z6557,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4186,(R Z7564 u52 52),(R u79 Z740 79)⟩,⟨Z1506,Z5176,Z1506,Z1506⟩,⟨Z2402,Z5848,Z2402,Z2402⟩,⟨(R Z3235 u64 64),Z6788,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3539,Z7028,(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4647 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z5365 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,Z6193,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z347 4),Z3745,(R Z7225 u52 52),(R u4 Z347 4)⟩,⟨Z1162,(R (R Z4804 u78 78) u91 91),Z1162,Z1162⟩,⟨Z2030,(R Z5498 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6409,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3987 u78 78),Z7429,(R u68 Z577 68)⟩,⟨Z1334,Z5059,Z1334,Z1334⟩,⟨Z2217,Z5748,Z2217,Z2217⟩,⟨(R u57 Z2953 57),Z6632,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4254 u91 91),Z7624,(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1539 96),Z5204,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2444,(R Z5870 u124 124),Z2444,Z2444⟩,⟨Z3321,Z6824,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3583,Z7079,(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z4708,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z5395 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6250,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R (R Z7263 u52 52) u95 95),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R (R Z4823 u78 78) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2066,(R Z5556 u124 124),Z2066,Z2066⟩,⟨(R Z2883 u64 64),Z6456,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4024 u78 78),(R (R Z7459 u52 52) u95 95),(R Z620 u15 15)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨Z2238,Z5809,Z2238,Z2238⟩,⟨(R u57 Z3013 57),Z6718,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z882,(R Z4314 u91 91),Z7673,Z882⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5232 u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2479 u64 64),Z5984,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3375,(R Z6876 u52 52),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,Z6939,(R u65 Z27 65)⟩,⟨Z924,Z4414,Z7754,Z924⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5291 u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6074,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3642,(R Z7126 u52 52),Z249⟩,⟨Z1108,(R Z4767 u78 78),Z1108,Z1108⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5429 u91 91),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2750 117),Z6306,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3858,(R Z7353 u95 95),(R Z466 u42 42)⟩,⟨(R u57 Z1248 57),(R (R Z4876 u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R Z6526 u52 52),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z666,Z4126,Z7512,Z666⟩,⟨Z1471,Z5161,Z1471,Z1471⟩,⟨(R u46 Z2302 46),(R Z5831 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3158,(R Z6762 u52 52),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3496,(R Z6990 u52 52),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4619,Z7834,(R u4 Z973 4)⟩,⟨Z1796,Z5312,Z1796,Z1796⟩,⟨(R Z2634 u52 52),Z6142,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u79 Z316 79),Z3725,(R Z7170 u52 52),(R u79 Z316 79)⟩,⟨Z1131,(R Z4788 u78 78),Z1131,Z1131⟩,⟨Z2014,(R (R Z5483 u91 91) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2786 117),Z6358,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z546,Z3882,Z7411,Z546⟩,⟨Z1311,(R Z4893 u78 78),Z1311,Z1311⟩,⟨Z2191,(R Z5728 u109 109),Z2191,Z2191⟩,⟨(R u121 Z2939 121),(R Z6562 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4196 u91 91),Z7578,(R u79 Z749 79)⟩,⟨Z1510,Z5182,Z1510,Z1510⟩,⟨Z2407,Z5852,Z2407,Z2407⟩,⟨(R u128 Z3245 128),Z6795,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3546,(R Z7051 u52 52),(R u68 Z160 68)⟩,⟨Z1018,Z4668,Z1018,Z1018⟩,⟨(R u4 Z1833 4),Z5372,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,Z6206,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3756,Z7231,(R u68 Z361 68)⟩,⟨(R Z1177 u95 95),(R (R Z4808 u78 78) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2047,(R Z5504 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2835 117),Z6422,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3992 u78 78) u91 91),Z7437,(R u68 Z586 68)⟩,⟨Z1338,Z5069,Z1338,Z1338⟩,⟨Z2223,Z5752,Z2223,Z2223⟩,⟨(R u121 Z2979 121),Z6654,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4278,Z7640,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1564,(R (R Z5214 u91 91) u109 109),Z1564,Z1564⟩,⟨(R Z2448 u109 109),Z5914,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3331,(R Z6837 u52 52),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3593,(R Z7086 u95 95),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4726 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5399,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2731 53),Z6256,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3805,Z7297,(R u65 Z415 65)⟩,⟨Z1211,(R (R Z4851 u78 78) u109 109),Z1211,Z1211⟩,⟨(R u102 Z2071 102),(R Z5560 u109 109),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u128 Z2893 128),Z6472,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4028 u78 78),Z7468,(R u79 Z637 79)⟩,⟨Z1404,(R Z5096 u91 91),Z1404,Z1404⟩,⟨Z2242,(R Z5814 u124 124),Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z6728,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z889,(R (R Z4358 u91 91) u124 124),(R Z7688 u95 95),Z889⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5261,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2488 128),Z6002,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3384,(R Z6892 u95 95),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z6906,(R u1 Z12 1)⟩,⟨Z901,(R Z4368 u91 91),(R Z7699 u95 95),Z901⟩,⟨(R u1 Z1677 1),(R Z5277 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u128 Z2499 128),(R Z6022 u52 52),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3606,(R Z7098 u95 95),(R u65 Z202 65)⟩,⟨Z1087,(R (R Z4753 u78 78) u91 91),Z1087,Z1087⟩,⟨(R u102 Z1954 102),Z5410,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2738 117),Z6282,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3828,Z7317,(R u65 Z427 65)⟩,⟨(R u96 Z1219 96),(R (R Z4856 u78 78) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2083,(R Z5565 u109 109),Z2083,Z2083⟩,⟨(R u128 Z2900 128),Z6493,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z655,(R (R Z4040 u78 78) u124 124),(R Z7477 u52 52),Z655⟩,⟨(R u96 Z1432 96),(R Z5107 u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2266 u42 42),(R Z5819 u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3075 u64 64),Z6734,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z6949,(R u65 Z32 65)⟩,⟨Z942,(R Z4524 u109 109),(R Z7782 u95 95),Z942⟩,⟨(R u106 Z1752 106),Z5297,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2582 u52 52),Z6102,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u102 Z258 102),Z3683,(R Z7135 u52 52),(R u102 Z258 102)⟩,⟨Z1119,(R Z4775 u78 78),Z1119,Z1119⟩,⟨Z1986,(R Z5459 u91 91),Z1986,Z1986⟩,⟨(R u53 Z2755 53),Z6317,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3863,(R Z7367 u95 95),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4881 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2177 106),(R Z5717 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),Z6541,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4160 u109 109),Z7525,(R u46 Z671 46)⟩,⟨(R Z1495 u95 95),(R Z5166 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 Z2351 46),(R (R Z5836 u109 109) u124 124),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3209 u110 110),Z6776,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3505,(R Z6999 u52 52),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4638 u109 109) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R Z5325 u91 91),Z1808,Z1808⟩,⟨Z2646,Z6170,Z2646,Z2646⟩⟩,⟨⟨Z334,Z3732,(R Z7200 u52 52),Z334⟩,⟨Z1141,(R Z4794 u78 78),Z1141,Z1141⟩,⟨Z2023,(R Z5488 u91 91),Z2023,Z2023⟩,⟨(R u53 Z2807 53),Z6378,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3978 u78 78),Z7418,(R u4 Z557 4)⟩,⟨Z1319,(R (R Z4898 u78 78) u124 124),Z1319,Z1319⟩,⟨Z2198,Z5734,Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R Z6584 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4227,Z7594,(R (R u79 Z756 79) u95 95)⟩,⟨(R Z1521 u32 32),Z5189,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2418,(R Z5860 u124 124),Z2418,Z2418⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6804 u52 52),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3566,(R Z7066 u52 52),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4682 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),Z6224,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3775,(R Z7248 u95 95),(R u68 Z372 68)⟩,⟨Z1182,(R Z4815 u78 78),Z1182,Z1182⟩,⟨(R Z2056 u38 38),(R Z5534 u109 109),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2846 117),Z6440,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z595,(R Z4005 u78 78),Z7448,Z595⟩,⟨Z1346,Z5079,Z1346,Z1346⟩,⟨Z2230,(R Z5794 u109 109),Z2230,Z2230⟩,⟨(R u57 Z3000 57),Z6678,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4294,Z7646,(R u65 Z843 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5221 u91 91),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2459,Z5968,Z2459,Z2459⟩,⟨Z3352,(R Z6846 u52 52),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,Z6920,(R u1 Z16 1)⟩,⟨Z911,(R Z4392 u109 109),(R Z7721 u52 52),Z911⟩,⟨Z1706,Z5283,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6046,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3620,(R Z7109 u95 95),(R u65 Z212 65)⟩,⟨Z1098,(R (R Z4760 u78 78) u109 109),Z1098,Z1098⟩,⟨(R u102 Z1966 102),(R Z5415 u124 124),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2742 117),Z6293,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3833,Z7329,Z436⟩,⟨Z1224,(R Z4869 u78 78),Z1224,Z1224⟩,⟨(R u57 Z2100 57),(R Z5569 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2904,Z6506,Z2904,Z2904⟩⟩,⟨⟨(R u46 Z659 46),(R Z4044 u78 78),Z7491,(R u46 Z659 46)⟩,⟨Z1450,Z5113,Z1450,Z1450⟩,⟨Z2275,(R Z5824 u109 109),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6739 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3475,Z6968,(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,Z4546,(R (R Z7794 u52 52) u95 95),Z956⟩,⟨Z1771,Z5303,Z1771,Z1771⟩,⟨Z2601,Z6114,Z2601,Z2601⟩⟩,⟨⟨Z281,Z3692,(R (R Z7143 u52 52) u95 95),Z281⟩,⟨Z1123,(R Z4779 u78 78),Z1123,Z1123⟩,⟨Z2007,(R Z5474 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2762 53),Z6330,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z517,Z3874,(R Z7395 u52 52),Z517⟩,⟨Z1289,(R Z4885 u78 78),Z1289,Z1289⟩,⟨(R (R u106 Z2184 106) u110 110),Z5721,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2932 121),Z6548,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4178 u124 124),(R Z7536 u95 95),(R u79 Z735 79)⟩,⟨(R Z1499 u95 95),(R Z5171 u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5843,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨(R Z3232 u64 64),Z6783,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,Z7010,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4644 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,Z5336,Z1816,Z1816⟩,⟨Z2658,Z6182,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z341 4),Z3738,Z7217,(R u4 Z341 4)⟩,⟨Z1155,(R Z4798 u78 78),Z1155,Z1155⟩,⟨Z2027,(R Z5492 u91 91),Z2027,Z2027⟩,⟨(R u53 Z2817 53),(R Z6394 u52 52),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3984 u78 78),(R Z7425 u95 95),(R u4 Z564 4)⟩,⟨Z1328,(R (R Z4902 u78 78) u124 124),Z1328,Z1328⟩,⟨Z2212,(R Z5740 u124 124),Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R (R Z6594 u52 52) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4246,(R (R Z7603 u52 52) u95 95),(R (R Z779 u15 15) u32 32)⟩,⟨Z1533,(R Z5193 u91 91),Z1533,Z1533⟩,⟨(R u79 Z2434 79),(R Z5866 u124 124),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6819,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3577,Z7072,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),Z4692,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z5392 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),Z6238,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3784,(R Z7255 u52 52),(R u68 Z379 68)⟩,⟨Z1198,(R Z4820 u78 78),Z1198,Z1198⟩,⟨(R u102 Z2060 102),(R Z5551 u109 109),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2859,Z6453,Z2859,Z2859⟩⟩,⟨⟨Z609,(R (R Z4020 u78 78) u109 109),(R Z7455 u95 95),Z609⟩,⟨Z1363,Z5084,Z1363,Z1363⟩,⟨Z2235,Z5805,Z2235,Z2235⟩,⟨(R u57 Z3010 57),Z6713,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4306,(R Z7654 u95 95),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5228,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u46 Z2467 46),Z5974,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3359,(R Z6861 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,Z6934,(R u65 Z22 65)⟩,⟨Z916,Z4406,(R Z7738 u95 95),Z916⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5288 u109 109),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6061,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3637,Z7118,(R u65 Z219 65)⟩,⟨Z1104,(R Z4764 u78 78),Z1104,Z1104⟩,⟨(R u102 Z1973 102),(R Z5424 u91 91),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2747 117),Z6302,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3840,(R Z7341 u52 52),(R Z462 u42 42)⟩,⟨Z1235,(R (R Z4873 u78 78) u124 124),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5575,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2916 57),Z6521,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z663,(R Z4048 u78 78),Z7507,Z663⟩,⟨Z1461,Z5146,Z1461,Z1461⟩,⟨(R u46 Z2296 46),(R Z5828 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6750,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,Z6979,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),Z4614,Z7805,(R Z968 u91 91)⟩,⟨Z1788,Z5309,Z1788,Z1788⟩,⟨Z2610,Z6129,Z2610,Z2610⟩⟩,⟨⟨(R Z306 u15 15),Z3719,(R Z7156 u52 52),(R Z306 u15 15)⟩,⟨Z1127,(R Z4783 u78 78),Z1127,Z1127⟩,⟨Z2011,(R Z5479 u91 91),Z2011,Z2011⟩,⟨(R u117 Z2783 117),(R Z6342 u52 52),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3879,(R Z7402 u95 95),(R u79 Z526 79)⟩,⟨Z1302,(R Z4890 u78 78),Z1302,Z1302⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5725 u109 109),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2936 121),Z6558,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4190,Z7568,(R u79 Z742 79)⟩,⟨Z1507,Z5177,Z1507,Z1507⟩,⟨Z2403,Z5849,Z2403,Z2403⟩,⟨Z3237,Z6790,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3540,Z7038,(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),Z4650,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z5367,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6194,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3746,Z7228,(R u4 Z351 4)⟩,⟨Z1167,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1167,Z1167⟩,⟨Z2036,(R (R Z5500 u91 91) u124 124),Z2036,Z2036⟩,⟨(R u53 Z2821 53),Z6410,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3988 u78 78),Z7431,(R u68 Z580 68)⟩,⟨Z1335,Z5064,Z1335,Z1335⟩,⟨Z2220,Z5749,Z2220,Z2220⟩,⟨(R u57 Z2955 57),Z6634,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4258,Z7633,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1541 96),Z5206,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u79 Z2445 79),Z5871,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3586,(R Z7080 u52 52),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z4714,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5396 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6252,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3792,(R Z7281 u52 52),(R u1 Z392 1)⟩,⟨(R Z1208 u32 32),(R Z4824 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u102 Z2067 102),Z5557,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6458 u95 95),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4025 u78 78),Z7461,(R Z621 u15 15)⟩,⟨Z1396,(R Z5088 u91 91),Z1396,Z1396⟩,⟨Z2239,Z5810,Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z6719,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z885,(R Z4326 u91 91),Z7675,Z885⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5233,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2485,Z5986,Z2485,Z2485⟩,⟨Z3376,Z6886,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3441,Z6940,(R u65 Z28 65)⟩,⟨Z935,Z4416,Z7756,Z935⟩,⟨(R u102 Z1744 102),Z5292,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2560,Z6078,Z2560,Z2560⟩⟩,⟨⟨(R Z250 u38 38),Z3644,(R Z7128 u95 95),(R Z250 u38 38)⟩,⟨Z1110,(R Z4768 u78 78),Z1110,Z1110⟩,⟨Z1977,(R Z5430 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z6309,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z469,Z3859,Z7356,Z469⟩,⟨(R u57 Z1250 57),(R (R Z4877 u78 78) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2164 106),Z5583,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),(R Z6533 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4128,(R Z7513 u95 95),(R u46 Z667 46)⟩,⟨Z1472,(R Z5162 u124 124),Z1472,Z1472⟩,⟨(R u46 Z2304 46),(R (R Z5832 u109 109) u124 124),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u46 Z3178 46),Z6764,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3498,(R Z6992 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4621 u109 109),(R Z7835 u52 52),(R u4 Z976 4)⟩,⟨Z1799,(R Z5313 u91 91),Z1799,Z1799⟩,⟨(R Z2635 u52 52),Z6146,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u79 Z321 79),Z3726,(R Z7186 u52 52),(R u79 Z321 79)⟩,⟨Z1134,(R Z4790 u78 78),Z1134,Z1134⟩,⟨Z2016,(R (R Z5484 u91 91) u109 109),Z2016,Z2016⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6361,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3883,Z7412,(R u4 Z548 4)⟩,⟨Z1312,(R Z4894 u78 78),Z1312,Z1312⟩,⟨Z2193,(R (R Z5729 u109 109) u124 124),Z2193,Z2193⟩,⟨(R u121 Z2940 121),(R Z6574 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4198,(R Z7579 u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1517,Z5183,Z1517,Z1517⟩,⟨Z2409,Z5855,Z2409,Z2409⟩,⟨(R Z3263 u95 95),(R Z6797 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,Z7053,(R u68 Z161 68)⟩,⟨Z1023,Z4670,Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z5382 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z6210,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),Z3757,Z7238,(R u68 Z365 68)⟩,⟨Z1178,(R (R Z4809 u78 78) u91 91),Z1178,Z1178⟩,⟨(R Z2051 u38 38),(R Z5505 u91 91),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u117 Z2836 117),Z6426,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3993 u78 78),Z7439,(R u68 Z587 68)⟩,⟨Z1339,Z5071,Z1339,Z1339⟩,⟨Z2224,(R Z5789 u109 109),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6656,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4282 u109 109),(R Z7641 u52 52),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1566,(R Z5215 u91 91),Z1566,Z1566⟩,⟨Z2454,(R Z5947 u52 52),Z2454,Z2454⟩,⟨Z3337,(R Z6839 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3594,Z7087,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4730,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5401,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2732 53),Z6266,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3806,(R Z7298 u95 95),(R u65 Z418 65)⟩,⟨Z1212,(R Z4852 u78 78),Z1212,Z1212⟩,⟨(R u102 Z2072 102),(R Z5561 u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u128 Z2894 128),Z6474,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4032 u78 78),Z7471,(R u79 Z639 79)⟩,⟨Z1410,(R Z5098 u91 91),Z1410,Z1410⟩,⟨Z2248,(R Z5815 u124 124),Z2248,Z2248⟩,⟨(R u121 Z3039 121),(R Z6729 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z892,(R Z4362 u91 91),Z7691,Z892⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨Z2489,Z6006,Z2489,Z2489⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41293 ok41293)
