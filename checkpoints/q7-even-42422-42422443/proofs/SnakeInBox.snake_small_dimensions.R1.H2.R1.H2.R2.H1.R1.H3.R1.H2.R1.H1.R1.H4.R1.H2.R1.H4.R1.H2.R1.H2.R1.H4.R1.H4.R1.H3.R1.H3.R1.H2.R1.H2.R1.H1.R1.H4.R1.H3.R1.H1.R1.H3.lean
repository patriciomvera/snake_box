import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s19630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035941173053407310) (lf 90117) (lf 90117)) (node (lf 1071961176328683662) (lf 1022408385615937568) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12691792317210438467608) (lf 990888681219424304) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153056760913527000)) (node (node (lf 7379454317793767374980) (lf 138550679928886) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101717107974297) (lf 140752723689542) (lf 101717107974297) (lf 101717107974297)) (lf 1843297) (lf 3162383)) (node (node (lf 12147925139) (lf 1135033558256893996) (lf 12147925139) (lf 12147925139)) (node (lf 98531217785703672605851654) (lf 1153030365788028942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175145191) (lf 3342681)) (node (node (lf 2617548835) (lf 9372081021903331885156) (lf 2617548835) (lf 2617548835)) (node (lf 1071978770998050958) (lf 6789194540624220913696) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1085498367919587504) (lf 15301927012))) (node (node (node (lf 1204359) (lf 1008923973335646294) (lf 1204359) (lf 1204359)) (node (lf 12550856883) (lf 1022425978070679588) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 1153042463234687032) (lf 122610245066907) (lf 122610245066907)) (lf 8389566557)) (node (node (lf 1206988890263601156) (lf 138552827412566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1024059) (lf 140752723886174) (lf 1024059) (lf 1024059)) (lf 141302345490593) (lf 3162395)) (node (node (lf 3825410069) (lf 9298194940028278063156) (lf 3825410069) (lf 3825410069)) (node (lf 5973286981) (lf 7969714097152671875092) (lf 5973286981) (lf 5973286981)) (lf 2056429) (lf 3506533)) (node (node (lf 1026913085091496068) (lf 140754333827084) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430134467) (lf 8117423164328507850784) (lf 14430134467) (lf 14430134467)) (lf 2023603) (lf 102263507337260))) (node (node (node (lf 1613957) (lf 1080989262411497477) (lf 1613957) (lf 1613957)) (node (lf 101716973625493) (lf 1022425978875985968) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 140751984590928) (lf 16980353243) (lf 16980353243)) (lf 141304358887647)) (node (node (lf 5435957263) (lf 139654889193596) (lf 5435957263) (lf 5435957263)) (node (lf 17114325175) (lf 6789194529629104635916) (lf 17114325175) (lf 17114325175)) (lf 1859747) (lf 3326247)) (node (node (lf 1270064574753816586) (lf 981897974504915022) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1794251) (lf 8117288050842128351254) (lf 1794251) (lf 1794251)) (lf 8389501029) (lf 3187075)) (node (node (lf 3288670245) (lf 1022407285298987028) (lf 3288670245) (lf 3288670245)) (node (lf 48934106488855) (lf 1153025969217847332) (lf 48934106488855) (lf 48934106488855)) (lf 16980549861) (lf 131948911886343))) (node (node (node (lf 598057) (lf 12080021548) (lf 598057) (lf 598057)) (node (lf 105015777091751) (lf 124807321092158) (lf 105015777091751) (lf 105015777091751)) (lf 69825364418639) (lf 3260675)) (node (node (lf 1812127763) (lf 123151745450028) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 6493974567954688507918) (lf 14161584323) (lf 14161584323)) (lf 108203214782563297027211302) (lf 3457359)) (node (node (lf 14832378005) (lf 9298140915524447191126) (lf 14832378005) (lf 14832378005)) (node (lf 1062970471896088716) (lf 8191246163922941165590) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 17114734831) (lf 100064618266629)) (node (node (lf 1532075) (lf 1022424877619511318) (lf 1532075) (lf 1532075)) (node (lf 122609976631447) (lf 8191183127821809025072) (lf 122609976631447) (lf 122609976631447)) (lf 16577781975) (lf 1144013270459334708)))) (node (node (node (node (lf 548871) (lf 117656804573268) (lf 548871) (lf 548871)) (node (lf 11216124826914660876304) (lf 1022424878290599968) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 8117540266714912718896) (lf 14564384969) (lf 14564384969)) (lf 1153056760108089528)) (node (node (lf 2885787659) (lf 138550948364346) (lf 2885787659) (lf 2885787659)) (node (lf 12416622761) (lf 124809468690512) (lf 12416622761) (lf 12416622761)) (lf 53332690018337) (lf 3326223)) (node (node (lf 10256777027746147745798) (lf 7600896326860307644468) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 127008023044291) (lf 1153040261392826382) (lf 127008023044291) (lf 127008023044291)) (lf 15638241481) (lf 3195229)) (node (node (lf 12013854883) (lf 1022395190134030348) (lf 12013854883) (lf 12013854883)) (node (lf 53331750412305) (lf 792721500716531744) (lf 53331750412305) (lf 53331750412305)) (lf 974965) (lf 16107217008))) (node (node (node (lf 1597579) (lf 1144031962157006934) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 1044959919126413348) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 972886377069412422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609606975724)) (node (node (lf 1187981) (lf 138553095848026) (lf 1187981) (lf 1187981)) (node (lf 434221) (lf 6493893502061884063756) (lf 434221) (lf 434221)) (lf 141302345441441) (lf 3178785)) (node (node (lf 5973155865) (lf 9298167919530025418806) (lf 5973155865) (lf 5973155865)) (node (lf 7047159881) (lf 792714903646765076) (lf 7047159881) (lf 7047159881)) (lf 2056431) (lf 3260777)) (node (node (lf 10846928731713944436742) (lf 1022413881966198798) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 981902380672499858) (lf 8560181050895361425440) (lf 981902380672499858) (lf 981902380672499858)) (lf 1859795) (lf 5637505029))) (node (node (node (lf 319495) (lf 1144039658134208517) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 1044959919931719728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980386013) (lf 1044957166320730192) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 3288604689) (lf 981883680853491756) (lf 3288604689) (lf 3288604689)) (node (lf 516129) (lf 7010591487311040937996) (lf 516129) (lf 516129)) (lf 107598678076773038304280612) (lf 3178809)) (node (node (lf 14698111123) (lf 8412697195586731589710) (lf 14698111123) (lf 14698111123)) (node (lf 13893197963) (lf 6789194535126662774806) (lf 13893197963) (lf 13893197963)) (lf 16980517101) (lf 3416479)) (node (node (lf 7046832169) (lf 1022425976996937748) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151126) (lf 8117360117232259432486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523800663) (lf 139646903238700))) (node (node (node (lf 1384583) (lf 14362001452) (lf 1384583) (lf 1384583)) (node (lf 100617327796375) (lf 124807723745348) (lf 100617327796375) (lf 100617327796375)) (lf 123710025162959) (lf 3178761)) (node (node (lf 14161191059) (lf 981902372551442476) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 6494001589552452780046) (lf 1613893) (lf 1613893)) (lf 9076870068535266394310) (lf 3260753)) (node (node (lf 990879889287708812) (lf 9298167939321234718810) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 44535523106831) (lf 1153043560464629782) (lf 44535523106831) (lf 44535523106831)) (lf 16040911055) (lf 12483338298)) (node (node (lf 26941055082509) (lf 1044959918186889238) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804653068439) (lf 8117423173124600873008) (lf 135804653068439) (lf 135804653068439)) (lf 17249001657) (lf 1008906381149601846)))) (node (node (node (node (lf 286739) (lf 125351037140999) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 1022438072430329888) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905540248) (lf 1153042462697816112) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1040507)) (node (node (lf 10403029131) (lf 138552290541646) (lf 10403029131) (lf 10403029131)) (node (lf 105015911211163) (lf 1022438076188426328) (lf 105015911211163) (lf 105015911211163)) (lf 53332555735073) (lf 3277077)) (node (node (lf 7896026202252887867526) (lf 8486430114392524308532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466154191170060422) (lf 1153043559927758862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909421) (lf 3342687)) (node (node (lf 55528894341157) (lf 1022413881831981068) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396716465226540187664) (lf 7010591498306157215776) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023669) (lf 16912449543))) (node (node (node (lf 7158066364012550996100) (lf 1144034161180262490) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639461) (lf 1022424878693253158) (lf 3825639461) (lf 3825639461)) (node (lf 53332555817045) (lf 140750776565830) (lf 53332555817045) (lf 53332555817045)) (lf 2089087)) (node (node (lf 1216014781417381894) (lf 139653010145376) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1564735) (lf 6493929530858903093260) (lf 1564735) (lf 1564735)) (lf 1153045214564941984) (lf 3326241)) (node (node (lf 14563877015) (lf 9298122885732774887482) (lf 14563877015) (lf 14563877015)) (node (lf 14564270277) (lf 8191246162823429537812) (lf 14564270277) (lf 14564270277)) (lf 2056395) (lf 3375473)) (node (node (lf 15503515811) (lf 1022435872199081998) (lf 15503515811) (lf 15503515811)) (node (lf 48933972254741) (lf 140748226428960) (lf 48933972254741) (lf 48933972254741)) (lf 8389566565) (lf 119855693643820))) (node (node (node (lf 1368199) (lf 1135033558256893957) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 140754334122032) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 8560289170271767347292) (lf 53332690034767) (lf 53332690034767)) (lf 17249067233)) (node (node (lf 10805715087) (lf 1026922976333217836) (lf 10805715087) (lf 10805715087)) (node (lf 466993) (lf 1153042460281896972) (lf 466993) (lf 466993)) (lf 9003074085041039229124) (lf 3195205)) (node (node (lf 981886983751221386) (lf 9371972923417646891086) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14832722061) (lf 8191147084731138834454) (lf 14832722061) (lf 14832722061)) (lf 2072813) (lf 3359103)) (node (node (lf 12416524455) (lf 1044959918052671508) (lf 12416524455) (lf 12416524455)) (node (lf 119311441748119) (lf 1153022670817132582) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575) (lf 98961684070407))) (node (node (node (lf 1384581) (lf 15435874348) (lf 1384581) (lf 1384581)) (node (lf 9076653869361651925142) (lf 1044959921273897028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140202699612375) (lf 3293449)) (node (node (lf 12013756563) (lf 1035947767908483116) (lf 12013756563) (lf 12013756563)) (node (lf 13490495683) (lf 792711605111881742) (lf 13490495683) (lf 13490495683)) (lf 1908841) (lf 3473749)) (node (node (lf 1318945) (lf 9298194964217533874272) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 1153018271965249562) (lf 113813078204559) (lf 113813078204559)) (lf 1958095) (lf 1089620)) (node (node (lf 12819243175) (lf 1022413882771505178) (lf 12819243175) (lf 12819243175)) (node (lf 9076798002144061571222) (lf 7969876242132420296752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248985273) (lf 1144014369970962486)))) (node (node (node (node (lf 1204357) (lf 138547525812308) (lf 1204357) (lf 1204357)) (node (lf 12282405043) (lf 1022408385884373028) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357961242) (lf 8560145035292481929272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2089211)) (node (node (lf 7453250302387237781643) (lf 16107044948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126002723126591642) (lf 140754334449752) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 141302345490653) (lf 3211543)) (node (node (lf 2214797335) (lf 9298167918430513791028) (lf 2214797335) (lf 2214797335)) (node (lf 5436416071) (lf 7969669061156398088212) (lf 5436416071) (lf 5436416071)) (lf 811083) (lf 3375461)) (node (node (lf 99517145063587) (lf 124803965648908) (lf 99517145063587) (lf 99517145063587)) (node (lf 5839167571) (lf 8117396142730743578656) (lf 5839167571) (lf 5839167571)) (lf 2007219) (lf 98964972404780))) (node (node (node (lf 565253) (lf 1144037459580928096) (lf 565253) (lf 565253)) (node (lf 7852171285) (lf 1044959919260631078) (lf 7852171285) (lf 7852171285)) (node (lf 1567305453124927572) (lf 8560289158177139441734) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 14093884496544365527102)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (node (lf 69823216705591) (lf 720652911562194956) (lf 69823216705591) (lf 69823216705591)) (lf 843875) (lf 3309861)) (node (node (lf 14563942553) (lf 9298185936127558189114) (lf 14563942553) (lf 14563942553)) (node (lf 1663051) (lf 6493974572352735019030) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3391859)) (node (node (lf 2751782949) (lf 140752723230734) (lf 2751782949) (lf 2751782949)) (node (lf 102762974726246480931749908) (lf 1153042461624074272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852433461) (lf 125353251864620))) (node (node (node (lf 204817) (lf 1135039056553410672) (lf 204817) (lf 204817)) (node (lf 34638307581975) (lf 1044959920468590648) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701903) (lf 17248952545)) (node (node (lf 11879587985) (lf 1026933971449659436) (lf 11879587985) (lf 11879587985)) (node (lf 1441185969377509408) (lf 7305586271203111387150) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 65427989127239) (lf 3162439)) (node (node (lf 10403094669) (lf 1144039658134208596) (lf 10403094669) (lf 10403094669)) (node (lf 129757137682628) (lf 8117396137233185439766) (lf 129757137682628) (lf 129757137682628)) (lf 8523735143) (lf 3473791)) (node (node (lf 15637749925) (lf 1022407285433204758) (lf 15637749925) (lf 15637749925)) (node (lf 135804250415303) (lf 1153042462026727462) (lf 135804250415303) (lf 135804250415303)) (lf 2023607) (lf 1035926879402246196))) (node (node (node (lf 1646737) (lf 119858847760436) (lf 1646737) (lf 1646737)) (node (lf 3825655861) (lf 1022435875957178438) (lf 3825655861) (lf 3825655861)) (lf 1144037465621479638) (lf 3244301)) (node (node (lf 10182836929063844724740) (lf 1144037459110920236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630279) (lf 8117396132835138928654) (lf 1630279) (lf 1630279)) (lf 108807456308923179341512744) (lf 3178841)) (node (node (lf 15100813465) (lf 8855473108646722584676) (lf 15100813465) (lf 15100813465)) (node (lf 131406606491791) (lf 8117306070738196004896) (lf 131406606491791) (lf 131406606491791)) (lf 13577312605488510992432) (lf 14630821978)) (node (node (lf 12819161231) (lf 1022435873004388378) (lf 12819161231) (lf 12819161231)) (node (lf 1777753) (lf 891809488611885104) (lf 1777753) (lf 1777753)) (lf 17248887001) (lf 1135009369739460666))))) (node (node (node (node (node (lf 90119) (lf 1135020364855738446) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 1022413883174158368) (lf 1450033) (lf 1450033)) (node (lf 12691792317210304249880) (lf 999895880608383024) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1153056760913526968)) (node (node (lf 1138699) (lf 12482936890) (lf 1138699) (lf 1138699)) (node (lf 12416639157) (lf 140754334302278) (lf 12416639157) (lf 12416639157)) (lf 53332690051153) (lf 3211535)) (node (node (lf 12147957909) (lf 1144040757645852716) (lf 12147957909) (lf 12147957909)) (node (lf 98531217821735768226848774) (lf 990869989521752078) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15638257865) (lf 3359067)) (node (node (lf 11208532131) (lf 9298240003512342544486) (lf 11208532131) (lf 11208532131)) (node (lf 1071978770998018190) (lf 7010555469509138186272) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1153054011731837104) (lf 15435874309))) (node (node (node (lf 1335431) (lf 1035945571099918422) (lf 1335431) (lf 1335431)) (node (lf 12282388643) (lf 124805576261668) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 8560289150480558047288) (lf 122610245001371) (lf 122610245001371)) (lf 8389501021)) (node (node (lf 1206988890464952324) (lf 139652339056726) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3959857197) (lf 140754334498910) (lf 3959857197) (lf 3959857197)) (lf 141302345474265) (lf 3195163)) (node (node (lf 5972893717) (lf 9298239976024551850036) (lf 5972893717) (lf 5972893717)) (node (lf 7047028805) (lf 8117288049742616723476) (lf 7047028805) (lf 7047028805)) (lf 1941707) (lf 3408231)) (node (node (lf 8412526037914533249156) (lf 1022398488803180558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 882793493264105504) (lf 14430134419) (lf 14430134419)) (lf 2056419) (lf 102263641554988))) (node (node (node (lf 1105927) (lf 1080989263820882020) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 124806381568048) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810651) (lf 999920069864292432) (lf 1810651) (lf 1810651)) (lf 141304358756543)) (node (node (lf 2214731789) (lf 837768490630152236) (lf 2214731789) (lf 2214731789)) (node (lf 139650796044470) (lf 792710505600253964) (lf 139650796044470) (lf 139650796044470)) (lf 1876069) (lf 3211569)) (node (node (lf 1270064576834265106) (lf 1035941170838667342) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1663115) (lf 8560009908611962896406) (lf 1663115) (lf 1663115)) (lf 7315693613) (lf 3219847)) (node (node (lf 3825541157) (lf 1022413882368851988) (lf 3825541157) (lf 3825541157)) (node (lf 52232641372183) (lf 6789194543922755797030) (lf 52232641372183) (lf 52232641372183)) (lf 16980549813) (lf 138547391594540))) (node (node (node (lf 79791760605869320014184452) (lf 12214255660) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015777091735) (lf 1044959920871243838) (lf 105015777091735) (lf 105015777091735)) (lf 12913153249393756520526) (lf 3416479)) (node (node (lf 10134659219) (lf 126450682986540) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 8191075022739054264334) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 3178833)) (node (node (lf 14832377997) (lf 9298167937122211463254) (lf 14832377997) (lf 14832377997)) (node (lf 129757137633420) (lf 999881586957221910) (lf 129757137633420) (lf 129757137633420)) (lf 16175194319) (lf 1105964)) (node (node (lf 12550758563) (lf 1022425977131155478) (lf 12550758563) (lf 12550758563)) (node (lf 118211661586583) (lf 8560118009296671146032) (lf 118211661586583) (lf 118211661586583)) (lf 16577781943) (lf 927841587856785462)))) (node (node (node (node (lf 155659) (lf 119855827861588) (lf 155659) (lf 155659)) (node (lf 16174686377) (lf 1022425977802244128) (lf 16174686377) (lf 16174686377)) (node (lf 14564384921) (lf 1153040263674527792) (lf 14564384921) (lf 14564384921)) (lf 1153055660596461752)) (node (node (lf 5033271307) (lf 139650460008506) (lf 5033271307) (lf 5033271307)) (node (lf 12416622745) (lf 127558583386192) (lf 12416622745) (lf 12416622745)) (lf 53332689952801) (lf 3178773)) (node (node (lf 84023517546404981246148614) (lf 8412553066105004310580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 127008023109831) (lf 8191345238716696985614) (lf 127008023109831) (lf 127008023109831)) (lf 16175145161) (lf 3342685)) (node (node (lf 12013887651) (lf 1022398488668962828) (lf 12013887651) (lf 12013887651)) (node (lf 62127843434513) (lf 8117360113933724549152) (lf 62127843434513) (lf 62127843434513)) (lf 958547) (lf 16107233392))) (node (node (node (lf 1335443) (lf 1008926172358901850) (lf 1335443) (lf 1335443)) (node (lf 6863008549520194945170) (lf 140752723410980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224362949183415074970) (lf 990900775847329862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153060609606975708)) (node (node (lf 1171471) (lf 139652607492186) (lf 1171471) (lf 1171471)) (node (lf 1024053) (lf 1152999579327774732) (lf 1024053) (lf 1024053)) (lf 1153045214564942040) (lf 3211553)) (node (node (lf 10268893333) (lf 8043708259921224646714) (lf 10268893333) (lf 10268893333)) (node (lf 13490512069) (lf 8117360107336654782484) (lf 13490512069) (lf 13490512069)) (lf 1958091) (lf 3309929)) (node (node (lf 10847144904496058220550) (lf 1022424877082640398) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734814781461) (lf 990879885126402080) (lf 46734814781461) (lf 46734814781461)) (lf 1859763) (lf 9060384812))) (node (node (node (lf 581639) (lf 1144039658604183652) (lf 581639) (lf 581639)) (node (lf 9002839869819446395028) (lf 140749300326448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2072797) (lf 140752387293264) (lf 2072797) (lf 2072797)) (lf 9408965512754617893054)) (node (node (lf 5436088337) (lf 1008905279020367916) (lf 5436088337) (lf 5436088337)) (node (lf 4228325425) (lf 8117396131735627300876) (lf 4228325425) (lf 4228325425)) (lf 107598678076771388835266596) (lf 3277113)) (node (node (lf 12550627467) (lf 9298140911126400680014) (lf 12550627467) (lf 12550627467)) (node (lf 14698504387) (lf 7010555464011580047382) (lf 14698504387) (lf 14698504387)) (lf 1974509) (lf 3441021)) (node (node (lf 7046897705) (lf 124804502519828) (lf 7046897705) (lf 7046897705)) (node (lf 103367511432038389123694614) (lf 8560081975002093977638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800631) (lf 139647037456428))) (node (node (node (lf 1646727) (lf 14630469676) (lf 1646727) (lf 1646727)) (node (lf 105015642742935) (lf 1022435875822960708) (lf 105015642742935) (lf 105015642742935)) (lf 140202833862871) (lf 3211529)) (node (node (lf 10403111059) (lf 1008923970718318636) (lf 10403111059) (lf 10403111059)) (node (lf 11953868501719538221060) (lf 8191102044336818536462) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9076870068535266394278) (lf 3342673)) (node (node (lf 120957017735316) (lf 8486529214475047567450) (lf 120957017735316) (lf 120957017735316)) (node (lf 52232238784527) (lf 720660608143589402) (lf 52232238784527) (lf 52232238784527)) (lf 1958119) (lf 12483354682)) (node (node (lf 3288702989) (lf 140754333909014) (lf 3288702989) (lf 3288702989)) (node (lf 135804116066455) (lf 8560145030894435418160) (lf 135804116066455) (lf 135804116066455)) (lf 16577798361) (lf 1035927978913873974)))) (node (node (node (node (lf 548883) (lf 126452897726548) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 1044959918857977888) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1153043562209460272) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 10403045515) (lf 139651802185806) (lf 10403045515) (lf 10403045515)) (node (lf 1126004372998078634) (lf 1022439175700070488) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 53332287299617) (lf 3293461)) (node (node (lf 963870386017198214) (lf 9298086853637220974644) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8486466157489772093574) (lf 1153049057485979662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 893003) (lf 3375457)) (node (node (lf 88253503491431971867082756) (lf 1022418279878557708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101553901350691461298454544) (lf 7231952427191074488352) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056437) (lf 16912539772))) (node (node (node (lf 106501) (lf 1080987064931844192) (lf 106501) (lf 106501)) (node (lf 3825639445) (lf 1022425978204897318) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057755) (lf 8191327255104513048646) (lf 68725987057755) (lf 68725987057755)) (lf 14093884496544902529118)) (node (node (lf 13892722831) (lf 138553766936676) (lf 13892722831) (lf 13892722831)) (node (lf 4228341815) (lf 6493947545257412608012) (lf 4228341815) (lf 4228341815)) (lf 1153045214564909216) (lf 3195173)) (node (node (lf 12416393365) (lf 8265123232001670463546) (lf 12416393365) (lf 12416393365)) (node (lf 15638012101) (lf 999880487445594132) (lf 15638012101) (lf 15638012101)) (lf 2056363) (lf 3408241)) (node (node (lf 15503646887) (lf 1022438071222370318) (lf 15503646887) (lf 15503646887)) (node (lf 51132995510293) (lf 8117540257918819696672) (lf 51132995510293) (lf 51132995510293)) (lf 8389566549) (lf 119855827861548))) (node (node (node (lf 1630343) (lf 1135033558995271782) (lf 1630343) (lf 1630343)) (node (lf 34638441930775) (lf 1022421581366280248) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701915) (lf 1153043565162250332) (lf 69825498701915) (lf 69825498701915)) (lf 141304358904033)) (node (node (lf 11879456911) (lf 1135009369000722476) (lf 11879456911) (lf 11879456911)) (node (lf 466977) (lf 1153043559793541132) (lf 466977) (lf 466977)) (lf 9003074085041039229092) (lf 3227973)) (node (node (lf 10805797013) (lf 9298194954321929224270) (lf 10805797013) (lf 10805797013)) (node (lf 14832672909) (lf 1153018271696814102) (lf 14832672909) (lf 14832672909)) (lf 7584211047) (lf 3383707)) (node (node (lf 15637749927) (lf 140752723279892) (lf 15637749927) (lf 15637749927)) (node (lf 122610110881991) (lf 1153025969352065062) (lf 122610110881991) (lf 122610110881991)) (lf 2089207) (lf 1026919680013271092))) (node (node (node (lf 1646725) (lf 16107044908) (lf 1646725) (lf 1646725)) (node (lf 9076626847213796245654) (lf 140752723673156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140202699612367) (lf 3326217)) (node (node (lf 14161240211) (lf 1135026961187029036) (lf 14161240211) (lf 14161240211)) (node (lf 15369543875) (lf 8117360104038119899150) (lf 15369543875) (lf 15369543875)) (lf 62129454243941) (lf 3490133)) (node (node (lf 6509830169) (lf 9371981940512506298464) (lf 6509830169) (lf 6509830169)) (node (lf 122609439694991) (lf 1153025968546758682) (lf 122609439694991) (lf 122609439694991)) (lf 1974385) (lf 1106004)) (node (node (lf 11879637135) (lf 1022424877887946778) (lf 11879637135) (lf 11879637135)) (node (lf 9076770979996205891734) (lf 8117450194722365145136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16443580633) (lf 927843786880041018)))) (node (node (node (node (lf 1335429) (lf 139646433132549) (lf 1335429) (lf 1335429)) (node (lf 12550840499) (lf 1022413883442593828) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357895706) (lf 990893079265935416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056411)) (node (node (lf 1155085) (lf 16912449620) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 1044959922884509788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 123710025212065) (lf 3227927)) (node (node (lf 3825410071) (lf 9371954894725486215220) (lf 3825410071) (lf 3825410071)) (node (lf 5973286983) (lf 6493974571253223391252) (lf 5973286983) (lf 5973286983)) (lf 109412288176133264657432618) (lf 3391845)) (node (node (lf 125906229436579) (lf 1022435872064864268) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107603027) (lf 8560118000500578123808) (lf 6107603027) (lf 6107603027)) (lf 2056439) (lf 100064484048940))) (node (node (node (lf 1155205) (lf 1144037459715145824) (lf 1155205) (lf 1155205)) (node (lf 101716973740197) (lf 140754334040102) (lf 101716973740197) (lf 101716973740197)) (node (lf 1567320846489067610) (lf 1153043563685855302) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 115457101795695841518534718)) (node (node (lf 1140973581) (lf 139653412798566) (lf 1140973581) (lf 1140973581)) (node (lf 12819325111) (lf 8117288045344570212364) (lf 12819325111) (lf 12819325111)) (lf 1876195) (lf 3162407)) (node (node (lf 14564139161) (lf 9298194943326812946490) (lf 14564139161) (lf 14564139161)) (node (lf 6107553867) (lf 6789122477532624715798) (lf 6107553867) (lf 6107553867)) (lf 7584194661) (lf 3424627)) (node (node (lf 3288670247) (lf 140754333843470) (lf 3288670247) (lf 3288670247)) (node (lf 1761367) (lf 1153043561135718432) (lf 1761367) (lf 1761367)) (lf 2072821) (lf 126452763508780))) (node (node (node (lf 335889) (lf 1144046255808168048) (lf 335889) (lf 335889)) (node (lf 93696104730989123407855654) (lf 140752723574840) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 52232909938767) (lf 1157564759124345056)) (node (node (lf 1204243) (lf 1035941170838618156) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 8191029986742780477454) (lf 1597507) (lf 1597507)) (lf 57731273252903) (lf 3227975)) (node (node (lf 14832328853) (lf 1144040757645852756) (lf 14832328853) (lf 14832328853)) (node (lf 120959836651660) (lf 8560117995003019984918) (lf 120959836651660) (lf 120959836651660)) (lf 7449927759) (lf 3539327)) (node (node (lf 12416589993) (lf 1022408384944848918) (lf 12416589993) (lf 12416589993)) (node (lf 119311441649815) (lf 7010591507102250238000) (lf 119311441649815) (lf 119311441649815)) (lf 17114783975) (lf 1135006071070359604))) (node (node (node (lf 1384601) (lf 123157382692916) (lf 1384601) (lf 1384601)) (node (lf 3825655849) (lf 1022438074980466758) (lf 3825655849) (lf 3825655849)) (lf 1144037465621479630) (lf 3260685)) (node (node (lf 10182981044251920580612) (lf 1035953265466703916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 47834057990211) (lf 1153022669206519822) (lf 47834057990211) (lf 47834057990211)) (lf 13282160193960214593576) (lf 3211609)) (node (node (lf 15100813457) (lf 9298194966416557129828) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 7231871362397781671968) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 13577312605488510795824) (lf 14630838362)) (node (node (lf 1071961176731369638) (lf 1044959918455324698) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53332287348821) (lf 7969885249331675054128) (lf 53332287348821) (lf 53332287348821)) (lf 17248886969) (lf 963883579015348302))))) (node (node (node (node (node (lf 155655) (lf 1144027564110495822) (lf 155655) (lf 155655)) (node (lf 7583703085) (lf 1022418281220735008) (lf 7583703085) (lf 7583703085)) (node (lf 123709622509769) (lf 1044931877553176624) (lf 123709622509769) (lf 123709622509769)) (lf 1153056760913395896)) (node (node (lf 1006739467) (lf 123157785346106) (lf 1006739467) (lf 1006739467)) (node (lf 12416639145) (lf 124809065988176) (lf 12416639145) (lf 12416639145)) (lf 53332690051105) (lf 3244303)) (node (node (lf 810731505810817156) (lf 1135039055815114796) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 127007083520195) (lf 140747018469390) (lf 127007083520195) (lf 127007083520195)) (lf 15638257833) (lf 3391835)) (node (node (lf 11476967587) (lf 9372081023002843512934) (lf 11476967587) (lf 11476967587)) (node (lf 8781650092016033906830) (lf 7231916398394055458848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011731804336) (lf 15436128358))) (node (node (node (lf 1597575) (lf 1080981567373705302) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 1022435873675477028) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 1153030369009254462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14020088513050675347548)) (node (node (lf 9731940491) (lf 123159932829786) (lf 9731940491) (lf 9731940491)) (node (lf 8389091381) (lf 140753059471464) (lf 8389091381) (lf 8389091381)) (lf 123709890961569) (lf 3244315)) (node (node (lf 3825475609) (lf 9372080995515052818484) (lf 3825475609) (lf 3825475609)) (node (lf 5973352521) (lf 8560009907512451268628) (lf 5973352521) (lf 5973352521)) (lf 1941675) (lf 3424615)) (node (node (lf 1026919682161262724) (lf 1022405085873045518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698569923) (lf 8560172043696106668064) (lf 14698569923) (lf 14698569923)) (lf 2056403) (lf 113254932512773))) (node (node (node (lf 122887) (lf 1080989263955099748) (lf 122887) (lf 122887)) (node (lf 828761849185206420) (lf 1022435874480783408) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353243) (lf 1044956066809086032) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106334)) (node (node (lf 3288473613) (lf 927840484519739436) (lf 3288473613) (lf 3288473613)) (node (lf 516153) (lf 8117360102938608271372) (lf 516153) (lf 516153)) (lf 57731139018789) (lf 3408183)) (node (node (lf 1270064576834265098) (lf 1135020364117213262) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13893198019) (lf 7305658333195195957270) (lf 13893198019) (lf 13893198019)) (lf 8389500973) (lf 3375485)) (node (node (lf 7046766629) (lf 1022418280415428628) (lf 7046766629) (lf 7046766629)) (node (lf 65426780905495) (lf 7305703377987562766374) (lf 65426780905495) (lf 65426780905495)) (lf 16443547829) (lf 138547525812268))) (node (node (node (lf 1187975) (lf 12482723884) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 140754334236734) (lf 101717107859607) (lf 101717107859607)) (lf 123710025195735) (lf 3547567)) (node (node (lf 10403094675) (lf 138546787287084) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 1153009475066789902) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 3211601)) (node (node (lf 14832279693) (lf 9371972927815693402198) (lf 14832279693) (lf 14832279693)) (node (lf 1695823) (lf 8191345243114743496726) (lf 1695823) (lf 1695823)) (lf 1974511) (lf 12080685108)) (node (node (lf 12550758539) (lf 124804636737558) (lf 12550758539) (lf 12550758539)) (node (lf 135804653068487) (lf 1153022671488221232) (lf 135804653068487) (lf 135804653068487)) (lf 16577650871) (lf 963870384875814966)))) (node (node (node (node (lf 286731) (lf 123154362794068) (lf 286731) (lf 286731)) (node (lf 16174686353) (lf 124805307826208) (lf 16174686353) (lf 16174686353)) (node (lf 15101272265) (lf 8191345257408394657840) (lf 15101272265) (lf 15101272265)) (lf 2056315)) (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (node (lf 833265998702641304) (lf 17181728848) (lf 833265998702641304) (lf 833265998702641304)) (lf 53332555800657) (lf 3195157)) (node (node (lf 819738705199775878) (lf 9371783757939645825076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7896134315035445444742) (lf 1153042460416114702) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175145129) (lf 3277151)) (node (node (lf 8338730055520019054755) (lf 1022405085738827788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192721) (lf 8560081971703559094304) (lf 62128917192721) (lf 62128917192721)) (lf 974931) (lf 16912449541))) (node (node (node (lf 1597587) (lf 1080983766262743130) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1022413883576811558) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 999907975236288582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606910172)) (node (node (lf 1215980696489771014) (lf 131956428636256) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1024045) (lf 5903624713299868942348) (lf 1024045) (lf 1024045)) (lf 1013431976714764448) (lf 3244321)) (node (node (lf 10805780631) (lf 8412643141396086767674) (lf 10805780631) (lf 10805780631)) (node (lf 14564270279) (lf 1153018271562596372) (lf 14564270279) (lf 14564270279)) (lf 1859787) (lf 3391851)) (node (node (lf 10847144912192706764806) (lf 1022425976594284558) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51133264076869) (lf 999887084515360800) (lf 51133264076869) (lf 51133264076869)) (lf 1728691) (lf 117656804573228))) (node (node (node (lf 1171591) (lf 1144039658738401380) (lf 1171591) (lf 1171591)) (node (lf 1098977826827436180) (lf 140752723509296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 1153042465382170712) (lf 1826911) (lf 1826911)) (lf 17249067261)) (node (node (lf 5436219409) (lf 1135006070465789996) (lf 5436219409) (lf 5436219409)) (node (lf 4228325409) (lf 1153025967607234572) (lf 4228325409) (lf 4228325409)) (lf 134705812644005) (lf 3350935)) (node (node (lf 14698111115) (lf 9298167932724164952142) (lf 14698111115) (lf 14698111115)) (node (lf 14698504331) (lf 792716003158392854) (lf 14698504331) (lf 14698504331)) (lf 16980484325) (lf 3473789)) (node (node (lf 11342766245) (lf 1022435872601735188) (lf 11342766245) (lf 11342766245)) (node (lf 122610110882003) (lf 1153018272770555942) (lf 122610110882003) (lf 122610110882003)) (lf 7986798679) (lf 819754097288069172))) (node (node (node (lf 1187973) (lf 15033172012) (lf 1187973) (lf 1187973)) (node (lf 135801968320663) (lf 1022438074846249028) (lf 135801968320663) (lf 135801968320663)) (lf 140202833862863) (lf 3227913)) (node (node (lf 12013723795) (lf 1144031961552699436) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 1153012773601722382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9076843046387410583718) (lf 3375445)) (node (node (lf 120956615032972) (lf 9372081016405773746266) (lf 120956615032972) (lf 120956615032972)) (node (lf 52232104501263) (lf 6493992588950267789338) (lf 52232104501263) (lf 52232104501263)) (lf 17114718415) (lf 13825515598)) (node (node (lf 3020201997) (lf 1022405086678351898) (lf 3020201997) (lf 3020201997)) (node (lf 9076798002144061571270) (lf 1153025970023153712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577667257) (lf 1080963975187660854)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912214021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 140752723378208) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 1153049059767681072) (lf 52233044189211) (lf 52233044189211)) (lf 1007675)) (node (node (lf 11476885643) (lf 14630469716) (lf 11476885643) (lf 11476885643)) (node (lf 1126004372998078618) (lf 1044959922616074328) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 12986944728738600517712) (lf 3326229)) (node (node (lf 1253401) (lf 1144013269855010868) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 5903633724897170210836) (lf 1646665) (lf 1646665)) (lf 909411) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 1022424876948422668) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12396716473473078722576) (lf 828750297735561248) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2007267) (lf 17046741118))) (node (node (node (lf 172037) (lf 1135030260460388448) (lf 172037) (lf 172037)) (node (lf 31339638464533) (lf 124805710479398) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605909) (lf 8560262136579375169606) (lf 68725718605909) (lf 68725718605909)) (lf 14093884496544902529086)) (node (node (lf 13892706443) (lf 139653278580836) (lf 13892706443) (lf 13892706443)) (node (lf 8523341883) (lf 6493974566855176880140) (lf 8523341883) (lf 8523341883)) (lf 1153045214430691488) (lf 3227941)) (node (node (lf 14563877013) (lf 9298140900131284402234) (lf 14563877013) (lf 14563877013)) (node (lf 15638143177) (lf 1153042460818767892) (lf 15638143177) (lf 15638143177)) (lf 1663147) (lf 3457393)) (node (node (lf 8486322021408760414342) (lf 1022439170734014478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135043605) (lf 1153040262600785952) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565) (lf 123154228576300))) (node (node (node (lf 204807) (lf 1144040758250029158) (lf 204807) (lf 204807)) (node (lf 31339772698647) (lf 1022424879901212728) (lf 31339772698647) (lf 31339772698647)) (lf 53332690001999) (lf 17249050865)) (node (node (lf 10805715085) (lf 1144016568389681196) (lf 10805715085) (lf 10805715085)) (node (lf 401441) (lf 8191020979543525720078) (lf 401441) (lf 401441)) (lf 9003056068993060733092) (lf 3260741)) (node (node (lf 10805797005) (lf 9372081009808703979598) (lf 10805797005) (lf 10805797005)) (node (lf 15906414733) (lf 828744800177422358) (lf 15906414733) (lf 15906414733)) (lf 8523751535) (lf 3408255)) (node (node (lf 11879653541) (lf 140754333892628) (lf 11879653541) (lf 11879653541)) (node (lf 135804653084887) (lf 999890383050244134) (lf 135804653084887) (lf 135804653084887)) (lf 2023655) (lf 1026919677798285319))) (node (node (node (lf 1253521) (lf 16912449580) (lf 1253521) (lf 1253521)) (node (lf 9076653868811560468630) (lf 140754334285892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9371954918371161194702) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 1144034160575987756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15369576645) (lf 8191147080333092323342) (lf 15369576645) (lf 15369576645)) (lf 62129454243881) (lf 3424599)) (node (node (lf 6509830161) (lf 9372026976508780085344) (lf 6509830161) (lf 6509830161)) (node (lf 122609439662223) (lf 6493992592248802672672) (lf 122609439662223) (lf 122609439662223)) (lf 62129454063665) (lf 14362386518)) (node (node (lf 12819243151) (lf 1022425977399590938) (lf 12819243151) (lf 12819243151)) (node (lf 9076798002144061472918) (lf 8560172052492199690288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443580601) (lf 1026922976333217797)))) (node (node (node (node (lf 1597573) (lf 139646903238740) (lf 1597573) (lf 1597573)) (node (lf 12148170915) (lf 1022418281489170468) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825607806998102042) (lf 999900278654894136) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056379)) (node (node (lf 9887652990688889487364) (lf 119861129461846) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 483381) (lf 140752723869788) (lf 483381) (lf 483381)) (lf 141302345490649) (lf 3277079)) (node (node (lf 5972893719) (lf 9298185932829023305780) (lf 5972893719) (lf 5972893719)) (node (lf 7047028807) (lf 6789122476433113088020) (lf 7047028807) (lf 7047028807)) (lf 1958125) (lf 3424613)) (node (node (lf 125906229469349) (lf 1044959917515800588) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107619411) (lf 1153022670414479392) (lf 6107619411) (lf 6107619411)) (lf 2023651) (lf 100064618266668))) (node (node (node (lf 1220741) (lf 1035953265466703877) (lf 1220741) (lf 1220741)) (node (lf 101716973740181) (lf 1022418282294476848) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305051) (lf 999917870841004112) (lf 15101305051) (lf 15101305051)) (lf 141304358953183)) (node (node (lf 2214731791) (lf 138554572243056) (lf 2214731791) (lf 2214731791)) (node (lf 140200551866551) (lf 1153011673955860492) (lf 140200551866551) (lf 140200551866551)) (lf 1892579) (lf 3211559)) (node (node (lf 1269787) (lf 9372080998813587701818) (lf 1269787) (lf 1269787)) (node (lf 1695947) (lf 7231844335302459260950) (lf 1695947) (lf 1695947)) (lf 8389533805) (lf 3252619)) (node (node (lf 3825541159) (lf 1022401787740766228) (lf 3825541159) (lf 3825541159)) (node (lf 52232775721031) (lf 8117360116132747804708) (lf 52232775721031) (lf 52232775721031)) (lf 2007269) (lf 131948911886341))) (node (node (node (lf 598033) (lf 1144052852273938439) (lf 598033) (lf 598033)) (node (lf 93696104730989123407757334) (lf 140754334187576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 69825364451415) (lf 3187075)) (node (node (lf 1543675923) (lf 1135020364117164076) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 1153003977508569102) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 3260743)) (node (node (lf 14832328845) (lf 1144046255204073556) (lf 14832328845) (lf 14832328845)) (node (lf 129755929673868) (lf 8191210135125922136086) (lf 129755929673868) (lf 129755929673868)) (lf 8523735119) (lf 9060057093)) (node (node (lf 15637815465) (lf 1022413882503069718) (lf 15637815465) (lf 15637815465)) (node (lf 135804250415255) (lf 828759093828583472) (lf 135804250415255) (lf 135804250415255)) (lf 17114783959) (lf 1135006071204577332))) (node (node (node (lf 1646745) (lf 138550545711156) (lf 1646745) (lf 1646745)) (node (lf 3825655833) (lf 1022439174492110918) (lf 3825655833) (lf 3825655833)) (lf 1144037465621446862) (lf 3293453)) (node (node (lf 83418980840614172431630340) (lf 1135032458745249836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 56630687948871) (lf 1153029266276384782) (lf 56630687948871) (lf 56630687948871)) (lf 132506789404901) (lf 3227993)) (node (node (lf 123156108083344) (lf 9371981942711529554020) (lf 123156108083344) (lf 123156108083344)) (node (lf 999912930287337614) (lf 747685504442744864) (lf 999912930287337614) (lf 999912930287337614)) (lf 141303419314353) (lf 15033475168)) (node (node (lf 1071953479747289230) (lf 140752723329050) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103971162662587912732344344) (lf 8191246178216592326704) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17248755897) (lf 981897977524863054))))) (node (node (node (node (node (lf 286727) (lf 117653516222469) (lf 286727) (lf 286727)) (node (lf 7583703057) (lf 1022421579755667488) (lf 7583703057) (lf 7583703057)) (node (lf 15101272279) (lf 140749300170800) (lf 15101272279) (lf 15101272279)) (lf 1108019664322756792)) (node (node (lf 1812045835) (lf 126456320278586) (lf 1812045835) (lf 1812045835)) (node (lf 12416639129) (lf 124809334456400) (lf 12416639129) (lf 12416639129)) (lf 53332690018385) (lf 3260687)) (node (node (lf 10256632912558071889926) (lf 1144052852273938476) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 127007486189767) (lf 8191327224318187470862) (lf 127007486189767) (lf 127007486189767)) (lf 16175145189) (lf 3440987)) (node (node (lf 12013838499) (lf 9372081028500401651824) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192783) (lf 7305703374689027883040) (lf 62128917192783) (lf 62128917192783)) (lf 1153054011597586608) (lf 15436144742))) (node (node (node (lf 1204363) (lf 1135024762902249558) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 1022438072698765348) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675162) (lf 140750239694910) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131228)) (node (node (lf 1155211) (lf 131956025983066) (lf 1155211) (lf 1155211)) (node (lf 8389091373) (lf 5903597691702104670220) (lf 8389091373) (lf 8389091373)) (lf 141302345474209) (lf 3277083)) (node (node (lf 5972959257) (lf 9297996782744185028662) (lf 5972959257) (lf 5972959257)) (node (lf 7047094345) (lf 6789194534027151147028) (lf 7047094345) (lf 7047094345)) (lf 1958115) (lf 3457383)) (node (node (lf 1368103) (lf 1022407284896333838) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 8191246169420499304480) (lf 14698569875) (lf 14698569875)) (lf 2056371) (lf 113258757996588))) (node (node (node (lf 188423) (lf 1135032458745249797) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 1022438073504071728) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843421) (lf 140752253059152) (lf 1843421) (lf 1843421)) (lf 9445881521099734106302)) (node (node (lf 5435957261) (lf 98961684070444) (lf 5435957261) (lf 5435957261)) (node (lf 516145) (lf 1153018271025725452) (lf 516145) (lf 516145)) (lf 107598678076773038304280644) (lf 3424567)) (node (node (lf 12550627475) (lf 9298122896727891165262) (lf 12550627475) (lf 12550627475)) (node (lf 14698537163) (lf 8191102048734865047574) (lf 14698537163) (lf 14698537163)) (lf 16175177957) (lf 3391869)) (node (node (lf 3825606697) (lf 1022424877485293588) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038939215151174) (lf 792724799251415078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800679) (lf 139646432804869))) (node (node (node (lf 1253511) (lf 688172) (lf 1253511) (lf 1253511)) (node (lf 135802102669463) (lf 1022425980218163268) (lf 135802102669463) (lf 135802102669463)) (lf 140202833862875) (lf 3383707)) (node (node (lf 12013707411) (lf 139646433132588) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 1153011674090078222) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 3244369)) (node (node (lf 87971266199692) (lf 9372081014206750490710) (lf 87971266199692) (lf 87971266199692)) (node (lf 52232238784583) (lf 1153042460952985622) (lf 52232238784583) (lf 52232238784583)) (lf 17114718439) (lf 12214902838)) (node (node (lf 3288703013) (lf 1022435872735952918) (lf 3288703013) (lf 3288703013)) (node (lf 122609976533143) (lf 855780691592855600) (lf 122609976533143) (lf 122609976533143)) (lf 17249001689) (lf 981884783385329718)))) (node (node (node (node (lf 548875) (lf 125351037140997) (lf 548875) (lf 548875)) (node (lf 131953274978448) (lf 1022435873407041568) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101272217) (lf 8560280138883256778800) (lf 15101272217) (lf 15101272217)) (lf 1024123)) (node (node (lf 9597722763) (lf 123159127523406) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 17181925456) (lf 1531963) (lf 1531963)) (lf 53332555800609) (lf 3227925)) (node (node (lf 963853893275631750) (lf 8043708256622689763380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486430125394151096454) (lf 8560289127390813863950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 1351717) (lf 1022407284762116108) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 1153018272367902752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 111830139851395718072385586) (lf 16912523388))) (node (node (node (lf 1597603) (lf 1135026961925505114) (lf 1597603) (lf 1597603)) (node (lf 3557187605) (lf 1022418281623388198) (lf 3557187605) (lf 3557187605)) (node (lf 1810525) (lf 1044943972181082182) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 9961593089371192508422) (lf 138553498501216) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8389042221) (lf 6493920523659648335884) (lf 8389042221) (lf 8389042221)) (lf 9445746397716005191840) (lf 3277089)) (node (node (lf 12416393367) (lf 9298086856935755857978) (lf 12416393367) (lf 12416393367)) (node (lf 15638012103) (lf 1153025968144105492) (lf 15638012103) (lf 15638012103)) (lf 1859755) (lf 3285391)) (node (node (lf 15503532199) (lf 124804099866638) (lf 15503532199) (lf 15503532199)) (node (lf 51133264076821) (lf 1044923081460154400) (lf 51133264076821) (lf 51133264076821)) (lf 9224480056518695862450) (lf 119852807585797))) (node (node (node (lf 1237127) (lf 1080990363466727526) (lf 1237127) (lf 1237127)) (node (lf 1098979476296204436) (lf 140749300523056) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690034775) (lf 1153043564893814872) (lf 53332690034775) (lf 53332690034775)) (lf 17249067249)) (node (node (lf 9731956877) (lf 1144013269854748716) (lf 9731956877) (lf 9731956877)) (node (lf 4228259873) (lf 140746884251660) (lf 4228259873) (lf 4228259873)) (lf 128108474179749) (lf 3522881)) (node (node (lf 14698373275) (lf 9298185947122674466894) (lf 14698373275) (lf 14698373275)) (node (lf 13624713357) (lf 8117360108436166410262) (lf 13624713357) (lf 13624713357)) (lf 1941733) (lf 3506557)) (node (node (lf 11879653543) (lf 1022438071625023508) (lf 11879653543) (lf 11879653543)) (node (lf 119311441748167) (lf 8560118003799113007142) (lf 119311441748167) (lf 119311441748167)) (lf 7986798647) (lf 927840488345157684))) (node (node (node (lf 1253509) (lf 15301640236) (lf 1253509) (lf 1253509)) (node (lf 9076653869361651925158) (lf 1022439174357893188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245099727) (lf 3260681)) (node (node (lf 14161207443) (lf 1008926169741606956) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910847266820) (lf 7305703364793423233038) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9076870067985174806694) (lf 3424597)) (node (node (lf 120957017686156) (lf 9371972933313251541088) (lf 120957017686156) (lf 120957017686156)) (node (lf 100949364644899552838074382) (lf 8191147086930162090010) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2089199) (lf 13825531982)) (node (node (lf 11879669903) (lf 1022407285701640218) (lf 11879669903) (lf 11879669903)) (node (lf 8191327264458147414166) (lf 882802289357127728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248985305) (lf 1135007170716205110)))) (node (node (node (node (lf 1138821) (lf 131950455947348) (lf 1138821) (lf 1138821)) (node (lf 3691405347) (lf 140754333990944) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961290) (lf 855785089639366712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2072827)) (node (node (lf 13624369291) (lf 15033172052) (lf 13624369291) (lf 13624369291)) (node (lf 1126004372998013082) (lf 140752723837016) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123710025212121) (lf 3162391)) (node (node (lf 1677910037) (lf 9298122882434240004148) (lf 1677910037) (lf 1677910037)) (node (lf 4899528773) (lf 6789077440436839301140) (lf 4899528773) (lf 4899528773)) (lf 909387) (lf 3514795)) (node (node (lf 88255274414894044227608580) (lf 1022425976460066828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1728595) (lf 7969822190140798730272) (lf 1728595) (lf 1728595)) (lf 2007251) (lf 17046757502))) (node (node (node (lf 303109) (lf 1144037459110920197) (lf 303109) (lf 303109)) (node (lf 3557072917) (lf 1022435873809694758) (lf 3557072917) (lf 3557072917)) (node (lf 68725987057749) (lf 8191345269503022563398) (lf 68725987057749) (lf 68725987057749)) (lf 14093884496544902398014)) (node (node (lf 927820697673220230) (lf 131956831289446) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8523341879) (lf 6789122472035066576908) (lf 8523341879) (lf 8523341879)) (lf 827491) (lf 3260709)) (node (node (lf 12416458905) (lf 9298167921729048674362) (lf 12416458905) (lf 12416458905)) (node (lf 1044953874296258756) (lf 1153043560330412052) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9224444023323630321834) (lf 3482023)) (node (node (lf 1384489) (lf 1044959917650018318) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632900) (lf 8560280130087163756576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852564533) (lf 123154362794028))) (node (node (node (lf 598023) (lf 1135039056419192944) (lf 598023) (lf 598023)) (node (lf 30239992635415) (lf 124806918438968) (lf 30239992635415) (lf 30239992635415)) (lf 69825498701911) (lf 17249050849)) (node (node (lf 11879456909) (lf 981897974504865836) (lf 11879456909) (lf 11879456909)) (node (lf 3825606689) (lf 1153002877996924942) (lf 3825606689) (lf 3825606689)) (lf 9003074083391570215076) (lf 3342661)) (node (node (lf 14832378011) (lf 1135030259721961556) (lf 14832378011) (lf 14832378011)) (node (lf 15906611341) (lf 7969822184643240591382) (lf 15906611341) (lf 15906611341)) (lf 7584211023) (lf 3441023)) (node (node (lf 12416524453) (lf 1022405086409916438) (lf 12416524453) (lf 12416524453)) (node (lf 122610110881943) (lf 8191345251910836518950) (lf 122610110881943) (lf 122610110881943)) (lf 2023639) (lf 1026919680147488820))) (node (node (node (lf 1384593) (lf 17046683692) (lf 1384593) (lf 1384593)) (node (lf 1515577) (lf 124807857963078) (lf 1515577) (lf 1515577)) (lf 1008928926708973774) (lf 3195149)) (node (node (lf 1220629) (lf 1135030259721961516) (lf 1220629) (lf 1220629)) (node (lf 1026930679425286276) (lf 1153018271159943182) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129454227497) (lf 3473751)) (node (node (lf 1297089471455625232) (lf 9372081019704308629600) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 131405532684431) (lf 738678305187987488) (lf 131405532684431) (lf 131405532684431)) (lf 13577312605488510992464) (lf 14362402902)) (node (node (lf 12819193999) (lf 124804905173018) (lf 12819193999) (lf 12819193999)) (node (lf 9076798001593970114710) (lf 1153029268558086192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443449529) (lf 1135009369605242938)))) (node (node (node (node (lf 1138823) (lf 139647037456468) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 1022424878559035428) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350171) (lf 8191345261806441168952) (lf 122610379350171) (lf 122610379350171)) (lf 2072701)) (node (node (lf 1206973497100812292) (lf 123159664394326) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 483373) (lf 140754334482524) (lf 483373) (lf 483373)) (lf 123710025179297) (lf 3326231)) (node (node (lf 2214797333) (lf 9371972909123995729972) (lf 2214797333) (lf 2214797333)) (node (lf 5436416069) (lf 720657309608706068) (lf 5436416069) (lf 5436416069)) (lf 1941731) (lf 3457381)) (node (node (lf 810740302977712260) (lf 140752723214348) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698602707) (lf 855771895499833376) (lf 14698602707) (lf 14698602707)) (lf 2023635) (lf 102258474057733))) (node (node (node (lf 1351813) (lf 1035953265466703879) (lf 1351813) (lf 1351813)) (node (lf 99517816152213) (lf 1022424879364341808) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 1044953867785797712) (lf 15101305051) (lf 15101305051)) (lf 141304358953151)) (node (node (lf 3288473615) (lf 139654083887216) (lf 3288473615) (lf 3288473615)) (node (lf 17114325179) (lf 6494001588452941152268) (lf 17114325179) (lf 17114325179)) (lf 1859779) (lf 3309863)) (node (node (lf 1270046982567772170) (lf 963883575726997582) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1663171) (lf 7969714098252183502870) (lf 1663171) (lf 1663171)) (lf 7584194605) (lf 3449251)) (node (node (lf 7046766631) (lf 1022405086275698708) (lf 7046766631) (lf 7046766631)) (node (lf 52232775720983) (lf 1153018272636338212) (lf 52232775720983) (lf 52232775720983)) (lf 2007221) (lf 131950321729580))) (node (node (node (lf 335897) (lf 1144052852877934716) (lf 335897) (lf 335897)) (node (lf 101717107957911) (lf 1022424880303865918) (lf 101717107957911) (lf 101717107957911)) (lf 69825364451407) (lf 3195139)) (node (node (lf 1812111379) (lf 119852807913516) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 1153006176531857422) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3342663)) (node (node (lf 10805747853) (lf 1144052852273938516) (lf 10805747853) (lf 10805747853)) (node (lf 129757137682572) (lf 1153025968278323222) (lf 129757137682572) (lf 129757137682572)) (lf 16175194343) (lf 98965106622469)) (node (node (lf 15637881001) (lf 1022418280549646358) (lf 15637881001) (lf 15637881001)) (node (lf 122609976631495) (lf 8117396151526836600880) (lf 122609976631495) (lf 122609976631495)) (lf 17114783927) (lf 1144013270325116980))) (node (node (node (lf 1646761) (lf 123157516910646) (lf 1646761) (lf 1646761)) (node (lf 11511025036863824265240) (lf 1044959921408114758) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1144036915530088654) (lf 3326221)) (node (node (lf 10182981059645284720644) (lf 1144039658134208556) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 98530627489893313900199942) (lf 8117459183229922230286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15638257893) (lf 3277145)) (node (node (lf 1335331) (lf 9298240002412830916708) (lf 1335331) (lf 1335331)) (node (lf 1071970524325265550) (lf 8117315077937450762272) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1153054011731837160) (lf 15033491552)) (node (node (lf 1071961176731369614) (lf 1022407286104293408) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12691760790363645214744) (lf 1153030368069730352) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 15638143161) (lf 1026933971449659397))))))
set_option maxRecDepth 524288 in
private def p19630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fac3f1855908be24f420387e5073a0bf437b493d8fe21fa4219858a92770da41e087fa8cdf19bc031493182ee12ce259869a925f249c07d89298df61a363a1868c924f0c84201492180c6027448bc9370cd5237606e8108850f14a414385828e77325433b46c78e7e1b1a393c73f0e76163a306c73d0df914ce35484df8e821a0226ec6fd09671cf435642b9858607ea143cce30a0213c446889390b36164c15c86051252137c1458137025e0a1c30e853309661372299c2b5056e249a259ca6503ea12ca26ec61d12760a7449044b3896e18342d2859b0a6214a430e84dd0e4e12cc29944dd8b8e15641f984dd07e11c9e2e3855907020dfc26ec44d05f218ec39284dc8a671874498829d122d12ce2e38559096618ec3ac87370e4e331c497829f11b912ce226845708c212cc4a644df8a1a14042cd85930c0a24a427884b70c3618342d285310a520834299808119060ac40fa804f10a60fcc1bf85590b8e137c4ab88269253186430e8497927a0a7c48342b999c6143415c89390c32217c24b897712520834040840b128d1bde2e683c70dee13724a3c6190c3611e2494c6190c3625b4298852915461144227895512ce0dec1c0840b01a6320a24bc93919c6143430c82b910be186c4b685310a52103c203808112ce035c0698cf3092e0e04551845b12a90ae667185010a1a13c446884b71272186c29885290572103c20384df1252251c2e4860d0a6214a430e804d00a61fe442982b506fe15644abc63b19b6200a4a3c08101ae2a8c24b835e926f1d0c33b4929904e337226fc44d09be117422f8827128e0204069838089bf1134417896101021184069838112950ae630d82b9105e337a15ccce30bfe140428684f111a212dc49c860d0b4e166c30e82b9126e25c42ac85c719ea102c098896312ae11741ce85b5056a18ec3ac87570e6e1cfc393873b09be163c0d3821504e624a267ac83519b90ae667185010c3a14a4298859b0b4e18342ff82b919bf24e4671850d0fde17fc67a8a5c8fdf04e4382c0d901010ae6229804f009a014402987f910a609cc1bf85590b8e1fbc40182b9067618ec3aa87490e0a337c40c48d18a52234467bc5070afd24e6294850b0afd234630e8939055a0a8446849398c3a24e414f88fc99eb0b4c50b490b85560a844854cf38a620d7a678c6b30cd519be33780fb0e5e1a4264cc06319321bfa677c063072a33a6674866c99db0e54675c6fd19d31cf43734ce78a623396020803b06b9338e294857e8a6714cc2948c850102338602682008d6b1cf435a4cdf873610c420b4cdd841a020266dc75919a2331a66cc13b0101335e62f85b30a261892114c229044e32ba333c6190ade199a66ac615057218da669c0d902f91bd639f86f499a31cdc3934ccf85fa2a0238ac7490e29329e25c8ca6999b171c2ac86329997034c05b4cc98a5a16a42154cc785fa137262cc3330101315e30e8c5705323164113822919611a863a086a0998b32640314c578c3a14d40f181e518ad330e2a5857e998315942c14cbf8ac2191265ec5dd0c89198e33187469977078429b4cb98c3a078415f856f0c96168414d4cb78ea61c0a31cc6110c7106ce18581b2996b157431c46378b9618da1fac44b06bd0fbe1fa859f07dd1d4618585e109de07e41c246358c22171c2ac863489c312e42704667857e191a2c6c2c10c8d162e22f86110b1218943a286670e061d442c6458988be0cec2ae86110b12162c3198c61082d32ce3a4870499630d341a58030995f0d0c19f803098c331843824cad840a15e2392c7250ead197625f84c100610b662e484610c6509f632e8681015d097613e825d02320b62398cc5b0e6132ae2aa8ca98c2218d22bdc2050af532860f081fe8e5b32843a847258e7e1c9228dc72d0a35329e17e84e08def1c9c39b86f6994b0e641e346338c2218ca651c70319431d4c3a24c9f8ad606d264ec0e30209326e2b58c7699331cbc3374225844a16bc07782708b330b7c187424f807e07340c181a2848b09142cc824e992f1a3464ac7430d5505161cf842682870514005814281cf03a407385ae9927086c1494c91821a17940874c8f843209c20d9c5e303650f561e683d50b5d108607984210751323601e813301010f96271832f07c92ebe0c181a0974b16fc12442e380a60b8c19e830c97472e8c5d2831f175d2e8e19383231745322e19e85368003003c00083b305d50f9602883e4991307240e28b74990f003400081e70325321602881d101010f960da802f06210f7e1f283df0b5d320e029832f010132061468c7f8b7e093263ec153049931ee0af824c8d671d0c3594c77839a31da63cc13702f931de028818303691b6600780030002018c17f86690e821b6263ac6170a9a1704314407580ea1042639c5710709318633187548a8712dc2db854318c131c610d824c98df185c225862e98db0fec24a4c6b89761342634c69b0e7a1a12633c61b068210aa2c6c6110aba0cec319858d082d1b3e22586170aa216ec31746658cca1b3a632c3310c01318e179803088df186c1cf846f068e1092630c1910995144630887030e0a199c33187450eaa189428886328e5b1d243964c5f8c260e6c21a841698bb0b7c19585bd05ed316e3a9875098b310ac2d6829898af10ac1d283a7006106ce25e856b036613ba62ac5df0c95) (ReplayFast.packedGroup 6 0x145c312872d0c6531b62dc872698cb16cc21a87290a22105c3aa85170c65317e27f856b09d11d3e379874e98bb0b7c1864c558ace176c196833509d1189e2248626975f0bac36b8062966715342e0862689a3142426842f58a9e0bd46354aa38a9a2a8a598c1df0a1d2b560ed828c8d7f19ac35f81a8852707841494abd888e12d2394ccb30cc61ca232fc65f0d052a8e2e08c6a953f112431546178126185a54cc093016d2a3e19e837a950715bc2e9864494eb15bc51d48dd88961d462a8862c8e9310dc63647438aa218a23a0c56d08da191239fc43f08491cf60ee850e8e6f0e6c377c33b082d0ede1db86ef0e0d0df6295837c8e6b0b7c188472f8ad21d4223ac04b08e91c1601987048e57111c25547298c1e335a268c4bb09a11c6e2e68cc68b1b18642c641ef8c3a07ba31bc04711b9169e0ed85a68843184431b41c18382321a1e6c3cd08411c5e06b820e898f12dc26340f9806a03e20cac0370329064e01b819285d700e417542ed80720bb2050c03301410276019809c813f00cc04f40a38066028a085c047021504260238108820f011c08340fd806a03f2056c045015902be02280ae835701240d541a9809206a207fc03501fd0bbe01c82ee832f00dc0cb41ad809206b207dc03501f50c06025830085ff012c17f430380960c0a388c7490e35005639780148dab1cbc36a46b78e5e1ada33dc72f0cf51c3e39787288d0f1cbc34346e98e5e1ba236ec72f0db91b4e39e86d28d371cf434d468f8e7a1a3a36dc73d0db51bce38b86f28e171cdc39a46ef8e7e1bba366c6cd0e211c26366870a8daf1b3436b47018d9a1c02375c6cd0dd51b7e36686de8da31c3c39546bf8e1e1afa35cc70f0d71197e3a1865e8d771d0c38446a38e861b42339c7430d4519c63a086ba80c719cc031466b8ce2018a334c66b00c519863348062802b198400a465f8cbe0052532c6111969189630786248c77184431d441b8c26106a20ec6130839105e30984168833184c20c44c9896e1322265c4b709951c0e30c87028c2f013466542878c2e0a1a52ec619197d28ee30c8cbc942f013c64849eb80a2327a4eac03d19391666029859885b3157416c41458c3605124d0c61d192525de0e68bae87cb074c1f241b580a206d2188c05306210c3e029830e861b014c18646498c321922323c6190c8d191630c86448c97186432549718c3231520d0c03f034110a630d8428884f186c213442d8c3610b2212c61b084910ae30d842a8c57185c315418d89820632277c4bd09dd043e027810e8223013c0884113809e044a05bc04d016d041601e8104821b013c08644d38976134a26ac4bb09a913b625e84ec89d712f427544e9897a13a20cfc03f033d068e01f81a2834b00fc0d242f780820bda149c61d05250a5630e8294852f187414b42998c3a0a6226bc4bb09ad18be30b862e8c5b185c31646298c2e18a2313c6170c4d24d63078934925f00fc497466d8a8e19b24b6c61b1991259e0208c5c83cf07ac0f38abc88eb033418c847492c7018c07c868d0cd5258618884bf05ca16ba0f2c52f03ca078c2d783a387420e8c01840998a5e026238fc12300721c7a04cc52d013219724abc5950b3a180249ac6130c2a24d24aac89108c222824a6c8af08a622a2305c05307dd13462de8c6509a1182630485910c15251e25a86f7881a1bda49ec131025e181249cc33d070124be03480230345245e5998ad506d22cc23a3c04f00a209d238ac7150e8d1ac625e86b08e07174c38147f18f1e1fc4468c2ad05421e823f8c7e50fe21d923fdc5d30ccd1fc6155878e8fcf0cec62f47e5807a00fc3a9c5bf18e11ac628085d50d611b8639b86e08e7300f401d8019002e05bc0b3841f02a11c7e1d8892e879f0f3c2d7471d845616ba389c5bf007a00fc10c828304950a6e0dc8a3883df07bc0fa829a8e0b018c48b80a28e07158432346b18abe13aa33bc7030ea61c4c24a466d897616f428384d0850f339c14345a58e6e1c7a13ec04504f902c602280b08b371cf433680628a531bac0bb86cd0d6111d61c9831399d2018a143c3130b26166c49c8ce30a1a14a42c188d1050e169439c85010ae6285c23a85ff0ced1bf60318cf103251a0638e873f0e9519de1698a5c88eb2a3c2c9859b0e72285c065860515320c94093849307261b9c37186e50e7a1d043a186fd0d0219dc2018401077611d418882df14ea00e41d883ad13aa2a7c646816501a626844dd8085013d11d6541804b078227ac097808101ae034c4d089bb010a02ba189c5930b3624e4671850d0a52160c46882870b4a1ce4280857306ca2a3c50b80cb08ea181454c8325024e124c3f383130fca2a0c069804b0102323409789d50e0a27aa3f3ca8f15320c941dd8ced080111d654784750816020406989bb0fca0dac1e98aa288eb2a3c1b2861b0c320c4c3f28a8301a60d9c0408aa3081e11d226ec4dd08011ce63f785a70c091c1606e83c10802042437cc6f90d2f1d0434b46f7881e02022d3c1370e09169629485410a0213c425b8531009a014c1bf85a70bfe1bdc3f285a48b1f1d2439c858e8fcb2a3c5418369137516962d2804f00a6166c1f987fb15320f0454146f7809e27aa2d3c531009a14a4029837f00a2013c30d86190b4e166c2c9860504e61bdc4f587e504aa29723f2c05114751bde1fc87f10fce)) (q (ReplayFast.packedGroup 6 0x24fe2ba8a46877b0d9c1de893e8df3042437c83fc9aff030c043809d0e771cec0bb4d7d863219a20a6c4bb098205326bcc04b008e278a2facd75142217d45074d759aea124c2488a909aeb2a1c2478a849aab29cc1d88a96937712ec25f82f692cf12ec25e8b310e7a0522408c4bd097e0f4c18847d5952e2a342498a148fa313cc55245f5891a2832273ca2913a208d452c44e3897612f403580690a1d0f9652c82d7149109a650e84c514a905360eb81a28293285452d82d7149903f60ef828c81db12ec25e807d00f6143a02bc14d029200c202ac04715ba03b42df804915da01541328afb01da012c58089d515ae015c58489670b7a17cc57e824f04d22c4a02bc9d515ae0124576805504ca2bec07680fd0762015c57e40fd80922bb43e8823515ce16f4127405781da012c4b38b0080ab03b40258b0100aa259c57e405589ce2b5c0258b0107ca0f6c58483e716220eec076804915da0ec402a87d100ae138c261824f15ce131411a8b130bea2bea02bc487160901561d88009000a015402b822d1aaa03f2304c6d505d5139e07685bf13a9139616f82f689c7002402a805707fa0bb436a86fe87cb03b40248aed00962c041f28b1309c62c24273807d00fe044401580e309ca06d2273c4e31612012c580804915da0f9458984e70c120442273c0ed00962c04016802b01c60c44272cad700962c040248aed09ca16442df89670b7a35d457e8ae70762131440844e380962c040248aed07ca2c4c07681310222038c2df89670bee16f456b8afd15f6093c134cae7046a13143ea40ed80922bb40258b01137626e4076813107b60cb41348111005a1a24273831084d3013c136826904ca180c271896087d70d1c1c040ed9afa2b940248aed00962c046bf8d7900922bb40258b01137626e464a802d005603b40da83eb00fe0c426bfcd7d15ca04b40248aed00962c044dd89b904d609b41348265044a0fac0874d7d80962c044dd89b91afe0fac6be804b160201246bc8aec87d70f8c1f585ae9aff01245768d7f00962c0413481891af206d26bfc1cf03a22bdc16b8afa9afb0124576804b160235fc1f28d7d0c1304bc3044d7f84da09943024d7d82220f9401586091af707440da4d7989c6139c30049d5825627526bbc183033d35d60d1824f03b213aa2f8c0d706b917a62f485f10b5d35ce06a835e98cb0e6c22f8c649953172c6544d718d0e1a9a2c3c5c9073a10cc28845858b0e14742c2471b89721c6a6b7c12d021d35b63128ca30ddd19de33b86ee9ad708145264b9f97122e7c1658b949ad311940a24cad856e32a22a9c4f30aa6191228bc4650a2d28ee2f084e88c8b14fc65645618ac228ea233c4670c89359e10c85ae8e671c443994c8f843e04041244c8789e6131a479c5d90506323a472c14f073e321a470c4370b66189246fc8e111e6237c21988e491e710c421b88f28fe314343f8808091c32384477843511ed32fe11a81928d1303bc07685ae8cc31b7c34445299ac219821b1ccbf0a1d0d5e1b1852306b50d461ab83510a6d089e0658529071d078e11381e30531359618b82dd01f635566aa82ea9ac7136c0d546c181961ab40bb430389b606ac18186df0d81322e17b854f1915358634b81069abf00cc06386609abb149429a835e87070904082437d86fa0e0a627c493189d1b5e17586d70cfd356e03f807b0821356633c809e927315b449c4d578a3a14ac1af4d558dae1a526a9c67509be02b213ec08d04f9354618e859a9a3f086468f4d4f8b8618ba6a6c12301ba0f0408540f181e216ba6a5c0dd01f5352626681a29a8f03e4005809c9a8b153c6a1c5bd09a51ae6133825f0b5d19f635c867c9a8333f407d4d3f899e0bda69ec0df01f534ce699809c9a771a6469cc68d01f534de005809e9a6b037407d868b0d2e18da349c6b90d2534c60428d309a6724dc3414d0181f234040844d31815e34b43414d2f81c20504084869b0d4934b649b809e9a57050435086749a53023c06780b69a4f16ac2ce82729a4b07540d14d2384920934690c1d70341347e2ec826e9a3b036463c4d1b8232344c07086850d36042262cc04118b1234e154829d11a534661d485ae9a2f1a042634d1581c2041a689c08d015d2fc6192831f17e134461928a8a946f29e451b84db1529343e1d780fa8da3098c089466b8cd61b4427d4d0d888e12b2366c6cd0d3d1cd619587349a1706040c94d0985ee0d62683cc6b05ea1cd2461c2ad05420aac4614cfb844233ea682c1b503f9340e07c8d018d1a1a62138c22104e126860f089a099ff07146624cfd8cf61a4267dc2bb0529339e2ec8ce699f3088415d829299eb03ac0874cf3850633b2673c5bf19cd33c60c885b7099133b610c8ba499d316f426b458d8bbe15bc2c64ce785061812671c2190506091a66fc0c301450dbe17e836e99bb0e6c20c4cdb8ade0afc3254cd7843631c2665c1e505310c2e19e8569061533262e28c6a8a33146420b4cc7811e00c22a2c5450c4932fe2ea84ee997b04ac0864cb584360a622e7c4b90b9e1c9a64fc1310225327610d8248992b04b40864c938a9e0bda62bc14f18ad32462b88536990f0d04221842a9907086c2d74c7183c20a62189c3130721317e3aa86630c491cfe2a085b10c491cb61cd8c648a2f0d0439f45138baa317a185c30b06f5144628884170a26) (q (ReplayFast.packedGroup 6 0x337273ac2ad119d32a615688d4920732a432882ad10ed23fe47f84f3120539ce060838f04fb09f43714e7180a2014c2774e6f830609ca736c53302ed37de04380c31bed39ae2a78c6a9cd3340c0834e6781be03e21dcc03500720ee272fc4b91cbd338e2df8ce29ccb0e7c2d745e38bc613b2731c2f706ad385e2a88e169cc3032c4984e5f8b9a1c9a72ec5670bb613aa643c2e9190d36ee2368dba92e30d5c195835a858315bc16089709cb700b40a84e5991120a7c43a4ba185aa0b1c5d04c6385aa2f7a5edc0eb1c0d0a5e15f82968b8b1714631434f869e0d5429b4b9197b60b545c84e5786620bda27fc4ff1cab17542754c638a9e31ac63184d29ca7081443b4e5180c61bac1c74ca98cae32a2727c13502090c260298309006133c64bb81fb040232c60ea8cb08e6713cc4c2453b8a7613cc2a9873319e13936098810e9c9707741074e49841e07fa173c2e7075133860288ce09c8f184c1cd858e9963034c1074c638336318a654c651118129d615b8ca8899311ac53a442d8a8216c4264421f8b5a087c658842c869b0d2c02b842708520e9c1a6803086970e941a584249c8b04040b54ccb865e0c3221fc43f18ad145e1cf85168fe3142c3f8472f8c3a332a298c4bd0e5d025e298809698bf14f462f43ff82460ffa050c1b90141090e0998242992f047c64b41e58c3a07924b0c05312c1373630e8dcc9a37038468d493181c224c2351c0c30d45390e08c81769a0f153c6834ca98aaa32a26bbc03f1aed389e1948e26899b04842664dc38182370a180c323060137261958dc89b3706e46cd4e41823e03ea71fc0bb1a61358e0df8d62997f070c65f4729886a1ca2362c0d70d89068e0ec81a29a9307646a4423b83ae08ea6e7c12b1b9d342e0dc8d0a870704cc1c14d1f8506347a38dc55b0e3538f60ea81a08da304bc3684637822e18da1e6c2e1079938ee0ed8716953f195c54f4055808a0152272c32b09c9317619889ba8a430cac62e42878a420a1a2ccc32b0b3125de01f8976812f03c404b815098bf317c6544e21843e3882114ccaf0452051c14c4929824624a270cc5d31c3138e6080824c9c6f0d04221842899b3076c66c46c583aa083a12dc58f0d8a096a702ce0505ed38d62b88d289c6717842764e31808e04742cd4cc9833e33240d04e2f8baa13a2716c2ff001e02ba715c40707dd38a62b8837e8347133c0d14d0f81be048c6874d7792ee35dc2e282f49c4f04a420142eb80721b4c2cd800905d5389649b8dea9c47009417b4e21843a00c270fc3d308ed387601781a09c37158c19e854b0a6d38663278a5c990718746414e178896353a70ac14b028e197254fc5bb153d384e2cb859f0c093846451889308b622aa69ccd1301c234e214bc1e1052d383e214842b073e11f2649cc9306bd0d6e1ad835f0a9e13923a6c74d190f16942654c3d8a76321a619c0d115312c1e5838c3d06d230ca706c6a10d15367606e8d9c9a97045c6a54e0b942e36d42d74e0987ce043a703c12f04c60432171c37d0e6a0b8c2b483809b8f24dc6f14303816e0d9418140f3861a371c18840f181e603c26f5c0851bd538162a784d29c07120c20a84629c0306040d44d1b811a02f408c8d1b1a5e11444984dff86ca344a6fec32d0101370e0468dc29bf7021c01980cb0232011c696cd2d0cd137e62f685f701cd37de39d809e9beb12840be4df386ea34a26f8ccc50dfe10026deccc50d5e05da6accd511ab134e663481068df704e46de43ff87fe34e437d4def86660bda6f6c32f0621093e2df824e815b02140564deb8176027a6f4c3310821379e063809e9bcb031c6f1c087013d374e08f8dd29bc310544524931823224c40844ddf82723776068817c9b3b045c69d8d9c9bb702ec1b58d309bb3021405d80ae9baf1a2408747038c9e1c0a6eac32d0619374e06e8c969b9f038c08746a3926e1a8c6e74dd18f2e1e540404dcf85d6003c04f4d51809635426e6c5bf04360f526e5c0190042020211dc23b0345090e082823d048616ba6e4c2df0e6a0c346e3c56909d534f608f8d3c9b8b0f5c6df4d3f866634fa6bbc1cd1aed370e1b480ae8cdf00d4337430185ba136c1804dc1810a02726dfc13119e936f601d80d5010136ee2b6864a9b730cf42b8837a86ef0dc41bb85368cfb037c1d98d648143028433e8d0a899b037c11a80f8849f13341274db781be048c1d7892981f624a41fe4db587c203bc0874db386ea0c3203ac07900e936c61ba8a989a6b045c69a4c9782ee325c07d4daf86560dd462e4dad811a02b2564c2d305922b226d5c3c113d128f616982d51479294e16982c914a536a6049865c9a4f02f468d4a1d93f2124c4fb414d850605324e2c04f00a2349a33bc39b0ced08c61188a1d046e27126d3c0bd135d36962ba8a0c9b47031c0514da18466048407c4d9f822e367606e810682e719e40b9859a9b1f07d44d54d8b9b1629c418f8a8a8537363c14d8a289b3708dc6854d99824e047c4e64d9784ca06d26cac0c31b27021c04e4d25897613046924d91819a02fc4d74231846608c44e04d8f838a06fc50c4d8d807200dc50f4d8b864e0c8c53446fd83021bf26c4c0c3019626626a3c59b0cd219e43468d469b0f09040a64d859516124c54a4811865a2042549ca93150a12245444a938926122c5494d838d3a04226c0c0df0e3d) (ReplayFast.packedGroup 6 0x26021f2c52d0a3e3af2142c4c1097e1b220a4c4bb097a05241f28285166217fc2fd828306662a5c53984bb097a256c1d684471539103628f85950c4d0a160a483e50b3a1654142840d12061802206c5fd0e7a2a92142c2850b3a149c29685ab0b4612ec25e8595109621344be890312ae103420386f712c2259454082fd12a202cc1bf43e582920a0c45f84bb097a14ec0a487d10bf617f432d88bf09ce17d4032806d00f2169c1f2896712dd17d632d844b0be9139e45f81490fa217ec142820f1ca6139c52443e5952a0f9452249738a3e16540b1862e92df2a2c52183e5840a0f924b3c48d089624fe49f8a9a8fa305243e880ed0bfe23fc4b3817d0fa9259e0a484bd09760a0c45f853b92de25cc48d853b11f11f4645f84bb097a259c4b787d112e5259e0a488bf154a0a141f28205149a38ec10780d3133e26e47428a8c8e7b053451584c518ba29ca0d4c16306b105262ce8595035203b439e88ff147a181419a814902fa259a531ca2b149a07a44cf4149897a12fc2ce85950c0a101c6f68335029212944b341498a4e14b42d48149093e10941bd8e11154128f64818595035212ec2608ca70b56091c47f873d01da22fc51e8a6302fa280a531c20519f2235414e88ce92db147c2ca862e91ff12ec25e807900ee143a45dc4bd097e345a39ec4bd097606a40ee873d116b01e410741a98b3a165430188bf1dae16742ca86070cae139c0d446c980ae25b2273c4bb097a22d427988ba87cb12ec25e88fe8503131445a41a9850229645148edb0352284c09c8cd3136e292405f80450386149c29781ff03fa09ac0be89e900f2035408d89bb133a362c0f48704835329641408a29038609442ce85ab024a0f941668a6303e209cc51c8181035219c4364827f045a27542734edb84de377c1f28a129daf16742ca8c470c050a0625d84c1034a12ec2608e3d050109be2ce85ab03ea07cc1374281897613040d085ab0b2a09246478281007e167403f806900ee07341398ed71db328f450282d114053b5e32e84bd097e054c0af809902fa043c05a830f1dae16742d484a109520fb276bca5b05a2293276ac4bb098238f26d2ca131b4a280a769c4bb0982329a768c52d0a3e0d7a767c605066a1cf26d4c0eb1b5131361ed837a988f240c32d458b8a7a162a4aecbb9189a124c623495b922a256c473895d0a762562766c5f707a93b2e248848f1881310e2e9865108cd30de285850d01012c2e6218b0b06d230da618cb0506da30c261dcc4b18760da458845dd8bba0e7c7604ec980d6019c2084ec78ac6014c02685db867a0dfa2bbc541199a13cc2bb87588acf159c2ed8e709d8b0cb41bd4ec38a0238ba760c04f00a60fda21ec43d06ad32f60718cbc9bfb014c6fe4ebf825e33d213cc2110b7209e412d455b8b9a156a31dc5c70c7531b61cd8c6c9d7b029c1b04ca783b206822adc55b194d399604880308c37186c7324ebb8b7e00fc01e824a8a630cf42984a5d8ca6297237ec0490df9345e197830e98c3150468b8c609d7315043a44d6d868210f41ac4d038a6a0d62630c4350e7d24ae150892a8c671cdc6308632883b107409e8cd691c30adc210472d81ba045c68145158b9614522e4c5c90e5918e62aa86388e930e6c21a8d6c8e2b0e1c47087150e91328e65188e09d6f0e6c21884511ad93ad629e88e08477012c024823a9d67152c2f04eb1887a319a319c55d08be18ca757c56d06f53ab619683109d57175c3034cf78a8e33da754c0d9041d18960498150892b0e1c29e84950e2a1892656c5cb19593a9e23c837a8c97174c32546fd83721bf2752c113021a175c34444b382ee12cc6cf4cd98662010402680d319b114ce05e8e430a6636b2751cc0b165a0ec45fb4c9183c23242377c39d08b61bba340c42d0d021cfa65dc0dd0cdd178630e8cba8b0f114c2c344fd8a8e13f2270c5c90bc108ee2e384e0830f061c11d4529809214a2181c1bf06053a0e2ed8e8299870d7c1ab8d57067e37bc6614ea18aca330a74fc1d904893a7622485c29a03153426b45778e16155c1c385768df30234697446b8ca611aa2b0c1170df111ae23585608df30374680462b8ac60dfa27ec55f09f9185608e86f88b87170c3154515842a185421884530736145274dc53503f917862ae84610c7513ae2f0856b09d53a66120816e9d2f111c258430b88d20c2a657c0a706860d7a179c54f195e00c41798358947715ac51d4c6f804231ba672c54b19c9335629e862498df019c0824c5f8aa231ba324c12f022114662aa8c5e8a2b335428c87570a2a1c9a28cc6130c661d5c28c87548bbf177c323c6470c9215b423b44e18ab2138273bc45d113d328e6518e769d2b05ac0b7809102a13a4e06880b69d2300fc01e824c9d1f111423749198562268228cc727196614622bdc53f0af51cb622e872c91ef232c48c82a911ed232e15582ad1195223e45888a508be223a65dc56519753a3619989ba9d170cbc1f744fd89fa1602744c21b052539a606e81171cd13a1e09c817c85270afc149473788621cda742c3871c7d0a0610c810305020922741c56709d1135e020803f09ad1cde22887369d0301940184e7f887a0d041af4e7d8d1e1b9a72fc5d70b7e086c0f28cb4843f087410f460f8b66183c1cc8e5e9cf70d1c21447e788b61f9a73cc5d90b7e0a0c3034e77886a)))) (q (q (ReplayFast.packedGroup 6 0x9944f08117122a094401a8cc50d3a367a0eec4bb0982077434e8687057628fc0f989ab01620d941b48e3d14ce287c45d81c514e10aee2738261058e297a013c699004e077648f84e6804f03dc01a8a310092256401389e1022e243406b866914d216ac25d84c1019a032c51f8a0903b638f409b8c8083570eec31b40d792ce29a2013c1dd14be009c51f80d7132a1ccc6c740d78d06077452f8027147e0aec18a807301ae076c0978959051a013c51880490d7a00d425d84c11c7a287c0c081b91c7606ac61b8a7109b6299c19689628e671a0c05d80ac8577035c0ed87d481af12f425f807901a6035c4d58a69132a37641b283690575009e5188049006a149c29784bd097e080c0dd81fd12de009c03c80b301a20c3c5048a6914ce047c6be402792de28c40dd80490d8600d40138a09023e1ccc3344027825e25642978527040607f40868027016e044c4b78a310376012401a817d12ea29ac0918669064a29a24bac4690a4e14b4626496f819a29a2399c203025e013c25d84bd062a1ccc53881df166217ec0408573007e00ec531820892cf0c946c585ff14d5077615885270a5e07ec53981db025e25645188049006a17ec0ee8a71051a17f40df896394d6048c3348a690b5612ec26085950196031c50489951c7a31ea4acc9591461257e065817692b32564486c1bf121a29c24acc2510d7a05347008a1e924b0eec25e84bf077e0f0c5358ead14cd247e13282511b3e278248dc049037e19a248ac049008e28c413289e0921b17ec539400d801a027235fc049143e36340c086be83bb12ec25e83150e6607745384733862a1ccc18e89078c4e299a47fc0dd12c515f60fa82c514bd143e296851f035107760ee857d0a1d235608f80f8919f139c27d8a5505ae28fa45fc1ed1a1515de22c857690bb16742ca86030c0a04d461b47df8afa1f7a41bc59d097612f42ca8ecf0c0513ee25e84c1039e06d2103c20709f51f8601e84c1097e024c07280308fbf23fc72547c9897a13040e981b48573059404c40ed897613042ca8e3d048d029605284bb01da0ae40108067125e1f840828230857303b415c87df119e0a7c2d1890c85730aa414e87c90b462352140c4470cb509264ed89e909b6278a076c595014a16ac12384bb098203b40a4c069034103b62d5852f01da0a640a484bd0b2a02941238c770a4e3b5415c40ed814a16ac75d85950492039432e8149097a091c63b80930292149c2978e1505860802052c0ed014a0a042ce859518ba1802140c9030501138e03e807f05190a061408149117e01f403f8e1705190a06076814909ce12f41408985014a22fc19588e709c6317451b831500f215cc42e853b053620dc63c883891cf212c53b48399072282a45fc9bb0149138e4c3865b09c62a9242ac85506520c9c54248559a222a5241bc1270926032c41b8cee90972a2c26d8a349073280426d8a12903b01f44dd47d1898212ec0d0474d8a8216c43a6873e8e670c8c1948a6a89cf12f42608d7a85770c3c53340a581da16742ca84e70c021ccc6c380a485030ab415d40a58fa21ccc1408655014a14b428f881d0e7a12ec4c782bb098a0ab44c0481d8a5a147c04d835c8fa31ccc1408655143e1d1c4ca81ed05751d1e296851f0e7b05941ac47338502195427380a50b5612ec2ca853b049a1ccc3a3873d143e271c11b8e7512491cf6262873c8e8f2604155891e8e7b28941d889c08e67257c15589148a7712ec2608d2089cf17f414080ed0a7502960768aa50bfa03b40a48733014a01f4146807300d6139c2d584bb098206845148c81057607b44ce810102ca0f961f2865c85770aec4834733850203b40ed8732814b139c07681490e7a04cc146803d098212ec0d080a501020aec42f40a5807a01942d18101117e02943a3473d81da130425d81a114522a54538828113a20ec44ac881f103a239c0c8891505160204106873289cf03b455286550503130425d8d210501138e25d84bd09cd0a0614084e30cb6165462f44e392060a0224bcaa514e61314515428181da12ec5528a73050228aa15dc2ad0fa214bc2d5884b053103b60a481df0bfe17ec15d849709c603b447f8c59051a1cf412086c90b5616540b28c7b09691cf60ef8149092e03b425d84c10b56068464045a38a5e16ac2d144978bf617fc24b859d0a4e14b42d484bd009e0134029885506fe0fcc4028ccf1051125e39e84bb0bf625bc2ff84bf1bde125c40e88e7186e0aa414589148e7b1cf428581df041a323239ec5fb0e790aee2fd82bb107220ec4b3896f186e0a2c48d82a911f125be293851f041a160a4b3c2bb11fe077c4ba85fb11f2083c6b547d5825e372c70342bb857617ec2ff87d51a3a256a15dc5fb0bfe23fc63c87d482930aec0a485950caa147c31443f58a5a147c1fa4965926e337a4adc5270a3e16042fd85828fa30a846544747933a28a40f6890705422352364c52d0a3e0d7213ac1f504e9125e6aa89d285771b2415d8283092d0aee2ce85ab05761d1c3e84951931a280c0f489fe917f130425f806d1d01212e3e587c91c291f460a4852d19f6339470a46c98b2a1b242d5824719f2125e46184968e7b149c28f85828e67149c28f85808d930524293851f1da63b542c04627897a12fc1ed83108beb28642628a308b47385414c453b8a4e147c2bf44e78e66) (ReplayFast.packedGroup 6 0xc9c06084f304fa0e420d2c3e50a5a149c055837f034904de25d84e514ed015e0028057141a04dc0e7c15f02c23b4209bce8d15160c7417c8527015614bc4e585a7039e04dc16580d90402010464284fb066209441328a8513ca35346ce8699126e189a165c0ab0a4e14bc0ff41cf94c214b417c852701560dfc52b81cf0596290a0e7ca57139601042ce85ab097a165476a8a23049608d448887cf1096073c30383310fdd169e4e5852d0a4e02ac1bf85ab097a165435e81f111ce169c52b8ed51446092c11a89108b4f12f440080d9139601042d38331150a250c1d78a87088e31e235ec035151601140558a431b2207242be8c5d150a048c2cd86790c4e0fd433789e501b6381a313c3af150e0d4c6f589988afb3174215c59d0b2a181a1fac11719750c3e20a83c31a5d0aee096817c832309942734057800a015c0c88a1101820d4c698898c8323015c002852d05f2149c055837f03220696768815702c20fd44dd807f034a38fc4c541a5897613040d085950b5609342978299061e08dc71f898e832314bc2d584bb098216540aa816312e6057c14c89cf1a4612ec26081a50856289a02bc2f90632030402280050a3e10bc0c880571da205540af89bd195e0aec4dd442b846e0c3e4848913054e231215dc0410976130425f806b00fe0ccc1988031034227ec4fc80db13de048c1d781c50cdd015e4f68057085e3b4202bc42f0a5a149c055837f0082147c2ca862f11220c3c4eb8159137e14b429380ab06fe030426084bf142a0aec02b842b086a10cc6a58e7d071d0aee296852701560dfc25e8051057620042fc883888571ff470a892a832310bc29682f90a4e02ac1bf85a9027a10ac2be8191086610dc4a041918afa123421785a90a5a04f421582f90a4e02ac1bf84bb0982189c4a4894b1c2e235c48781a50322317451246278afa10bc29682f90a4e02ac1bf843112da25122bec31901820e3c37184df1b850f9625d84e4877b0ebc1de439395120da453e432f825a33d2187c04f01d60c3a15dca0d141e02ac293852d009e014c1f289d706fe24ec505426f86d60db453b401182121a7c3808400800f1cec6f540058352004400289c702c22824003812714d6128c5394007800a271c0b08a0902ca26540ad89f3000e365449b86ab018600442408176802300144e38011065e0eec1378a6b05760f9c533831b0726056c0b0816513e628244ca8127000e365433c860d0802124c5344393800a271c15d80e3065e09bc1f28392884b030c49843e58b3a16a4027805307e50e4e01e83e484df147c197801107ae2784137852d06b10cbe00289c71b9e0aee4f081a904df00144e3815b02c227cc1378a0885730134663426f8232038400289c702ca265404380071b2a19e433a869b0d6a1a84083813f04a20a7416988cf14aa28c46c38d0b143d06a6296809b8a3e0d62008c52d0a3e00441b08a6f002229b404d89f3082a14b42d48425000a271c29785ab0a3e16540af8a09053218bc2428933054225a204dc005138e026c0ac8994813714b4008851f01360d8204ec4851c85009e02687e0802329bc5348027013a2824065801113e606a44f08925126106a604e8a0903520b5416486bf147d06a600289c701c600f40278011057102760028161138d009e5348a6f000a271c24581611411001e0f681eb000d0046002815b138d0016002802714aa071c0e18007947e3b5450f4005804e2954090800513c2037400880f90576001a008c02714aa12ec260822d0351001e06e804714d2009c52a8121006a12f425f868b0d221a5c66283151b160c6453383110776042c12882550f9228c2002ca69004e29540908035009e1ccc0038691013a00144d580450cd224dc1378a1f046a133407c89f301b60044187c4c1097e00ec732426f94d2027401a8733004e29540908005135601143348937000e1a4402784c1097e00fc35e822d01f2036c06f803113e60244008cdeb132900160038691009e009c52a8121097613040028a1f007e36a44f980df01f208b40d24005800e1a441378a3f14d20274399804f004e29540908035046a133407c89f3000a00446d4866900761acc4ca81e9032509be027802714aa048476a8a1f046a133407c89f301b636a4037826f021902760138a55019a030451f857d1355001e15d8a690e66009c52a8121006a16742ca8cc50096299c003832d065e181a003c03514d21ccc0138a550242331402289ab0096299c003800500061adc33d86e9097a12fc18783110c4e0d941ba83bb14d629bc243892907260ebc53687d5197e027450f89951daa058c76c47d5808a26ac0248a31040a07cc51f4733862a0c9418c890714d51afe0fa8a5e8a1f07a428746bd897613040d2450f810e031404e41a9846a069450f40d786ca0bfa013c0d7147e009c16a8a08804f035c51f8027057624dc296851f0a1e06a44ca450f814612ec26081e91a42287a06bc0d71356143c4ca8e25004d143e26084bb1c7a287c013868d046e14b428f835902ba058c4f98a0901be23520eec23701f1035e0ee8a3105761af406b850f1412047c50f81b901a6076c0fa820f14be1afc38182b701491af60ed87d08a1f009c35981dd1462287c287899503da366a15dca69018e032c4ca850f1411077606b8a6903ba03340608a3f03e626aa0eec1dd09ce)) (q (ReplayFast.packedGroup 6 0x3614093885514fe012c13e899d006636f213ec00506a6015a13ac0df0cdd09be2b9820e849b272c0ad89f684770f940024137804e00140618a1d026e021c0198d58839f12f42608d87053628840da83c104ca2762080c98f1b0e264a058c1cb038a295c6c38a22814b0c941c78ceb07f9015e00284bb097e37bc01380051aea21541de87d1014a096405880571362269c1818127006e071403186eb135e0ef44dd807906560e541c78573041e08ea02bc027000a010428f84c1097e015c0938d990232279c071804f195e00c202bc0b1004e05c408084b5095a00141de87d1014a096421588551aea01042ce85270a5a16a413781cf053607140e4805109ce286c14289bb04ca01e4195820f06fe0fcc02b41cf800a0ef43e881cf008a009c6ba8dbc839f00dc0e7827d02b227ba058c027014a09640028d75136e2a5409381770d52137c4dd80b1065613ea11dc57513520da45204101800a0ef43e880271aea16ac28f85950c5e08ec080824d11ed08ee3db82ad1069040628f85950c5e00140138d750082130425f8caf0062040447b40a5800a010402680a50cba023c76841ef8096012451940a5800a01041f2804d050a26ec03c823b07da11d405280270856255c42a85ab0806256c13a80e31da207d40f78d991aea34a41b28885056a089c530427583e616742d485ab01ea040413a84e288eb01342ce85270a5a16a46d48a9907e63a9a201c51f0b2a18bc32d43ed804e35d411d842b000a0f944ab89bb00f20ef4293852f0c9a193c76883ed0c86083c0fd84e71cf223da1f6c5270a5a0dec694423b804e255c0b8859d0a5a147c256823b014a0fb41af423b800a0ef44dd802707ca255c32b8d75097a08ec2018659130622d425d84bd12f621444808205149229145218a4109ee049c0658d510d81100e013800512ae01344dd823b0cb201e40208285077a1f4442a8d75097612f41078475107a20fc4b588fb12f208145238a49148a286c5218435024e100c0e280cb193111d6002804d137601e41de802707ca255c0b884ad04761964107844d00820a143e884bd095211d415688f0895312f415688e288eb16c40138d751d7210d46308a87152229ec5138a47127e049c01b81c508e908ee11d8005009a0ef43e880410b56147c2ca85a3118609340808caf0cb908ee0138171095a1134215800512ae33343ac870b0b4a0ef4026865700821f4442a85ab0a3e130425f8595047632bc0188e390cb212a44918553119912a62db8543187a241211dc02702e212b42268ccd0eb2334411d870b0ab200141de89bb0cae01e41f28d750cb212ec4bf884711fa083c322820509ea29145218a41024e032c26d8df1145a0f04273826513b90fb63218dbb1a510ef603f89ba8607012c1f289ac84fb00dc019898e84df009c7368dac84b3032c6d341cf806a00dc4e041a593f62a2c4f48e61152a36ac53f40578ca611fa013c005034a009c02b81cf01a2149c29684bb103a13947688d291bea0dea0e7c027034a129c0028057137601f46ee4057804e069402b8005039e129c2d341cf9366073c4d1859d0b52096425484a1135e0f944d8837d136a0fb41de89ac84b32074137817c81b7038430a402780ae001425d84bf134a37bc509853b13fe071401b804d008212f42608a0d064e09f462e8a0f01b6280c6d2857d019a009c35a8e3113ae038c32e808f12a209640e88d9684b32804685822d13a9009e066802713da19e4373830304b22842181c3530a1e263212ccc5d141e12341ca40db98ba16742ca860704fa013425f84c10082283406d80c7131a023c01880e313ae3174507853b13fe07cc500818101a6284c19381db191a0cac50583c10605036e29d89ff03e6280413e8c5d141e009c5098a0d064e071401b804d0082130425f8529131a023c01880db01c6275c08e82588a53280402489ed1426283419389ff038a00dc0438d2d13da021c5008c5d141e04744eb89d5045a02860f680a084fb284c5068327137e09f44c680c70b0214a40908123140a336450745298a7627fc0f98a010092284c0e28037008219a449b85291bc627b2294c1f31402013426084bf012636a401889d701b60966294825903ea281a2c0ca0d04fa263406389bf14260c9c29d89ff038a00dc02680410a4e147c6d2858112a21f043138da913ae045c38246278f8226344df89ed1b2619e4313859a84fb26fc13e86278246189a13ec04d097e1304020808f0062036c4df8a0d142614ec4ff84bb0d7a033450181f31402060435f80f90d1619c46b1827c8d7f26fc11b89fe83bb281c4ff81f31402036c4df89d704b2358434581dc8d7b284c29d89ff038a00dc50683270d7a331437f835318ba28444df8327141e12341d784028d7b12ec025827c8c4f3174507457d8b3a16541fc86068a7714ec2be439383be3232137c52d0a3e35ca0d2c00518ba0014746895680af001425d84bd097e015c1b28599034a37bc62e826f0726189c25089568c4f00142d3c9bb097e12ec6f7807918ba16742ca8c790c0d13ee545836914fd0b2e1b28459111d069625e83650b32282c1b48a0c80af001425d8057034a09f62728a0a834b001425d84bf1bde04dc05585270a5a14bc2d584bb097a0f941bf8a7f034a05544b989f505320b2c13e8953110e0a9c46d42cb929e2364153892c84fb) (q (ReplayFast.packedGroup 6 0x44c1f48688849b0d94165888f08a222aa11dc0330605085634386dd1c59084e16e831705d9080618f80390196049433441f3826a04142df8383066217fc2f68e0505c2090a0eec135066210442fb85ed0bfe37e41218383074238120d2c5df08f106460618de2829b00d40198aac826f00dc67f40b782ae04b4075810d065e024c0688cf9016e11bc0a84073823a0422037c5470a0e350a036c039063e2eba020c36d17f100fe2e986510e8100ee56381ed177d006e26e81768033157c7614017802e006c00c821b00820ab414f87f68033006c2df8e90802f006c00b87c305421f943d04017802e006c389879b0b961dc430f81a50fca1ee43d084b70b6a085401d806f0f7e29d43aa8e4700321ec201dc01b0fca1e84389879b026e1dc40d287b90b6a005c28a84490f69006e3b880170c2200fc25b85b500da00ec03987990f8605343cd85cb056e084422287b10736391c13c8755034e29d431a801a829b01b43cc8cf9053a1e8209bc4450f6101ce03682ab0f3101c62aa857880df1f0c2a4819080db0aa415687db0083112c01dc03b00820d5a01fc03f0fa606943ed82ad0f3100fe154814d0f7100f62aa8644803b011c1fa401b8f7e1ac43dd40198aa200ec020834108820d8200bc7950ee2006400d80170ff61da200bc5d30c9e005c66d8768802f15bc00b86430ed201b403881e11c91006e00d82a10c9a1e3a00dc28f00de01b42b780191886006a00cc03d0ff601bc03680190902006e0be87391505006601e80190ff6234200cc7fb0b1a174c30c8019003600743be878f099216ec2068e9d07521c7201ec6510efa193c3c4864f0c9a00fc3b6806f00da19442e9856f00e201cc01e844d026e192c66d89350ef20e6c227878f0ece1da43ba85b31d6a0854298874b0b9e1e1201ec7790f1e01bc036817d007a00ec29e8ca3027a059a01fc03f008208040ee81f3040311443bc41f38f1e16cc29e87490ef107be2d9853d0e91077641688570b663ae475b88430a7233a20e7c549089606420d9c4550e29005e036801708e602da056c085017634cc05641918caa18b20a6c54f0b7a135a09bc14d0102113416081371ba206cc0e7877508ae06443be41cf9d1e1e3c67c88d083671db422c877d08c2145c3ba41918076010421e4137889a0b040a680810ef204dc6e8845f0eda05340408cf90ef211340d982c11ba21dc43c28769032212e42e387130eca084c7238755056a18d20d2c5c11a0106462dc87130ec9053622682c1029a37420bac051009a14d42958200829b05340ba877708c21dba0bac053009e11342f283f7073e05ce3b7845f0ef50536029804d009e11346398347029a1dec2298e2b0efd05363bb845d0ef504de6e8877908ba1dd2080c049168e011456d81f916ba07cc1638b5080bf32fc34984cc80b3034c00282e90a5a147c39e80d3026e016402f8163013714b400282e90135017e02f89a50182283202cc4c101a612ec71e805f00b216a42d5810101ea05540fa81dc826f017c09b8a03019a283209bc0d30b5216ac0aa80f5020204dc06080bf148504de6c889a8820300ec26084bf0571035e00282e9098a17d4134825513b1034e00282e90d91017e065805f04b207d41648a6081630b7417f405f8192032c521405786323312013c31d198900160028c5d000a3a34002805706a6034c02f80b101a6009c0e2842b036e0724080805b0322035a080c4bb0982068450d40d789ce09440f9814d1382263c4ec89a7015a31a46cf405f836e12ec26081a10535009e05880d3036e10ac01384bb098236144e881a100be016c013829b09ce094413284b313d102c6069842b000a015c01384bb1b0e139414d815b09ce099406b80b11b0a0692058cd870536139c132805b036e071405881cf13b227bc249893081af2a540e28a2481a7001402b8855004e034c5428a950196035c08083531376266c0ad807900fe27e46f1867f0dd60e542b98575041e2912080c0d3047629e406b8027150a032c54a8d99139a00d46a883e481af001425d84e5085609dc13e810101a6266c0138005150a032c42a81ef1376035c4fc81731bc5035e02b885501a609f44cd842b04ee04040f78027150a032c25d84c100fe056c6cc8669126e028c0d081ed1449034e01380d302ea009c069842b10aa08ec0f78285024e093401a866900c624dc34686df000a015c11d8027092629dc5498481024e01042ce85a906a6266409b809f1bd6107c005800f135e39040268da907f60fcc06b8476849b009c06984930856001402b8855047607bc093827706a6093408089990607371c33440d3800a015c013830300ae001442a842b050a08ec1de81ef004e049c13b83ed08060404069866900c624dc3758de308ea27240ad89f488eb11d44dd824d02b601e403f83950ae615d410789f088eb0d944e589bd072a0da42ba89a30c2e270a069c1ef004e049c13b810100c61bac069440386a600121f6c855085608ec0f78027024e00d42cd83e58d5a0f92069c999132e0e541b485730aea26244c880d303b6083a1f2c177004d0ef60f78027024e09dc0028041137601ac1a98d89020219a403189370dd60e3c53b89991bc627dc04f8deb0db226bc1e08da913c9040601a8037006604044c541ef83de06446bc430386a63622142c005097613940138a8b0196) (ReplayFast.packedGroup 6 0x18ee2488485180518be02680cf010102f605e8b048c5b07540ed824a8c4f030c05e8aa88c3f05e40bd80808c2f124460346138ad639c2307c2d505a22e722e7c11f0b9d182618c8c348c0f014c19580808beb062463b8c7e808b011456c45df89e621c205fc0bf018a2a9a2eec0dd0215168e0f585a28b9f048c08b8b3e8b8b04640938b18804f012c01342018d1a0802152c5bd18d5002608f8d3d04ea1a44004860883571a5c0d58410828718dc34c85610ce60a940a140b186d2370c33080b08b8317042e281c903762f3a2e2c5c1178606fc5f145c1837a072c0e38bca8b732f440dd8be484c7098c324401397c230742ba8c2280171c7c1d8800b002613f22dbcb6d03da2aca1b1c31906ce0d8a2d8caf706d22ffa0f3cc3b06d60d9c58041978386071c5df4195863e003a01dc1e70075061e19885ed0bee061c2a185ae801b01b4348867b0d6e065c0ca805b0019000618f80c7071e1b9c37286d3126e000404f401181c20c9400845278a5a149c1bf42e787520b9c0b282e106b90256049809503fd168e01a8d4687ff0f0406e83fe89ff15ac27f4189831206d22bbc9610aee0c422cdc63108a6168c47744538b36114c22b88e88b3723d422788ec8b1f163c2cd88b08b4f0cf42b4837e83a701440e980808597120416545a388ba23aa2cdce771149164e6278c4a898b07b4262886e8b1f163c455844f1145163e22b84531139160e2eb85828b1b122c2448c408b073a2c30045818a4a1474670457d839637ea2bbc02d005e08aa165c2cb08a622322b7c4c5064619aa2b2c21d0341157e2df82830c0515362dd864d0e8515260ec81df0495150e17082f68a83021c09f453b81ba368229bc0bb1b2514c601980c5198914a60688db08a03047418d83c10801004608e801089fb1b5c6f3446b81c20502230c4bb0b7a16ba21fc1351bd1001e05d8006885b075412344178ab218ea1dcc73506fd0bce05382f2850b179c287403f8a5210fc3c185310a6e140427884fd007e171c1428c6507710a1614283b9855a1ea2142c03908c20a843ff87f5088e0a1201fc3b90a8600fc29d43b9867615041dc881b08d6201a1dcc0370b6610d41cd83b90de21bb42d28cb7085a105c424844d0ba629722a1c2ad0f49150601b871b0e4632cc38887e7085a203a27ec5310a6e13f2280c5310a6e119c27ec8410a8216c427e87210de6140440a453b855a1f1a29bc2ad0f7a141c2334531855a1ea42d9843507721d3c66a428d83ae0a3221fc529055a0a843d7875d087e1e7a294ca9f0f19145674d8e288a1f039c72743cb8dea0e6430782570795140621a83b987360ee227ec037007216c426544fb84aa39a2276cd9b046e1adc348806c802f005c42e44e7802e3852271c0170b45138600b8c3689bb005c6fe44d7802e315a179c01705e5132600b8e5e8613005c18444b9802e17121a6c0170699087e00b821e887f005c21f4229802e08a2259c0171c4112a600b872e8747005c1d141e5802e079204cc017013111f600b89468303005c37b40d9802e1972018c0170061020600b8080803f054c00f80d901a233cc2b2818105860a443a981fd12ee13f463b418199e6159400f80d901a201dc32785850b0614042928181087a087468241818aca193c2c18525030207f200fc5bf003e11f43278e190ba6180c300849f18f111f6679801f05860fdc63c84678cb23a8200fc0170b7e33cc00f8c37051604e45d283f70b420b0c3278604803f33cc2b285070046007c010806702fa19646538753087a0b0c0a885a108cd11d62ad872509c111c625b85b70422163a02bc04b00ad11be3098c6c813b030c04e44618b62318222cc0370df911262da8eb8888b16cc3a441dd98ba0772220c61d19210b2e31882ca887b16fc63e406d822e01b2206c0df1b4102c618b80b0880706e470043f78b7e32721fac5bf19050fb62df8c8e848f16fc1234101808e04021f4c4710bb90f962df8d48877b164c2ca85970b22090a1d0c54b19850e0e4dd8c8a85d716fc63d40978a5a025a036c0dd01f1003e1758679013e000c007806c86f30b846f740578196015a1b1c11701ba0f0c10a8d828683396415082ad10c90ae6029804d05710bb6176843308622062176c80b086e20ba0b9c04d00a605cc15cc33d1c5106ce336885a82e71e5c15c87810ede1dfc0b982ed0f2615041bc878b0aee1e1c1a0877703661dca1a0c34100a60144012806900d638cc1b1851d1a110de615c817306820094035854b1a110dce1d980dd022e3592176c173004a01ac1a085511a110ae617682b906c31dac153876285730ae41b0879285db05cc1a0814f1c1d0ae63bf817300ce01940298051009a1dbc22c8793166619540be878b070e0dcc23e877705720bb4616848f05fa2c1c3c385f90bce13b21b9cb3300a6013c1cf85d707e617e42e08023004a01a40358aa3033e38121b0c54d1a9d0b1e1e08b0682e711ec16381730efd0c0e5b0836916c50bfe033806502f905ce3bd81730ede0ae4218877285db014c0268bad15c60da45d342c788f620ec418880508a20ae4218881e8573014c0268b0a85372a3c1be8e351aad0a162a5833d06b20ba400285e08303159467b897680bf060402f427d86f20dcc29b424b8b7e092a13cc3d7193d09a6093848f02ed09660688c78821b04bc6da86b9021a))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc4528435112d017e02f88950866226a129c39f18cd08fe176880d106a10d4415423b97da2d4c1298be484570234235421f8922257a10ec59b08a623e2038ccab0e6201c20fdc51d0a4a07ea0ffcc1d05a62eb20fbc14f08f107a62d3833d1aae0ee41ab4189831230aa0f3c5bb0c5106d60f38c311875033606080cd15ed062e06280c7180d02fe05f862683130db45814151827610420a6c5df10dd048617083a882030d5c2a88b3306be0cfc17b40f591ba0d02009c01311ba03ce3fd834081cf039c60a40bf819202fa073cbcd09b62ffa072cae906d22f1205ac2d31841025e307866a812b12446de409398222cb41d98bf68123141404040138026373c09a80f50ae602440728105012a194409a856d08223b141a38092812b16fc0f4856d08e611b4321863d08223b246ad85fd18aa0cb410780950c4a025c1bf40958b7e15b40c44091802604d407a856d0122053473d8093826a15b430c86510bce17bc2088ec91d8a14b41a2834901ce143c2598d188027004c04880f50ada186405a814d0bf201f42f385ef0c96336c04a809303f2397425f80f10886054205ac013012203d42b685f90bce17bc3258cdb069602540fc8e5d1d5a0dec1a38096812b0fac04b838080bf10dc21888a88027024400982c1193d004e32881e9012203d42b683650c3215cc2fc85fd1d92356c74381210bce17bc325820f012a053403e8cb9067a24e41bd82c1016a07e40fb80d91cba15dc0798dc906a2341c4b0822d005e19540d0821f00be1a2408082d7040a004c434844f10d504062e081010cc1025607a856d012215cc326864b03d2356c10785ef0bce3a1c2fe85f9012a39ec19e89391b723b1416081f903ee15dc6e4822d0d1206d40ff818b0c7507fe36986d707661afa0dac89b0542220a04accb9012303d423685ef03d215cc6ad820f0bfa17e4764821d1b7e18f432184730ada1864048815d012a0dd40498e83031205440788c5d0d91025607a846d043a17bc0f485731ab6083c31e864308e615b430c852701e2328404a8150812303d423685ef03d215cc6ad820f0bfa17e4764821d1b7e18f432184730ada1864048837501263a0c0c4815103fe03c20c4c61909ce051c13881e103f606d40c486f081230cf42b9820f0c7a190c239856d0c32149c1bf80f1065a0d6c0488ca102a108763268297068107a63288074831712142ba818a829b128c208833d1d89040632e8693044e122c080823b16dd017e2e08121029a2ae45c4805f03d22dda07ac0f50bce193466d834083ff31740d4418b840a0b5c46f8c1a82230d5c0148343192503d624e80f5022210fc0ad815906ad044624e858d093a04442fe80751ab63b242b283ed174a1b9c10e82f2822312742c6849d0c9a03d432185f90bfa17bc08880751d0e2a642b98d5b041e1b9c16686410c8607fc6e286410c7a190c30c8c5d079a0d3c07885af031608ac12882bd047e1ac47348648847f194c2ba86c1058a2e0a088c14f08ed03d624e85ef0bfa17e4320863d0c8618642d48135087e104462a86dd050a039c07a81111a3e35dc67140f5826a104417a80750ae6356c10780f50c7e058416640f591e615cc03a843f0dba04d420882f5062a356c26e820f0c7e05940b084430caa08fc12381890b82164c32985750de603d456482cf047616da379c6ed170a13145ba423f81ce08fc0d086f18b5e00bc1d4463f91e610fc03a85731ab6083c31f81fb19e21bca36ec1a902ca1b222d4c49d0b5216362218476829b19540a6858c8b531274378816a83ff18fc0ff404180822bc22b2cba50aca091206cc5ab0b520362329c2cd0ca61b745c646f38312091a378c0751d0d1bb655a82d1156d1b665c582d1173116362c686d30dda011c47f42cf95921b6416746e79d0e05ba36cc3270e090116023804486970d2c37846d78dce2eaa25fc4bf0a5a1bda358c2d50d61149e40885268c8b1b6436b42cf85a60b545f141218c8a048215ec8c311a509c615e8270859b2e7c16682d7059e305a02fc05f163d09d608f82748cab1954379404580960112090c121162a046c58e46538ca60b3c16b8c188def0c4475740f581ea04640928b490aea2d6a32ac0c90ca91bce32a80cd018a2ae2378c0291cb512163788c49090a3112378c48b0922314231fc5251a0503d608c812516a9036607a80d88aef18640fd8e5d0c7e15da376cb390aea2d0a373cb8b0aea2eda02fcb7d172a2dac02f8b768dbb0b4436046d985a60b545ee46d797120b445ca4593808e164a369c6d3163d192632482d7059e2e42322c11f0c891a4e349831f064e2fd2369cb1b0aea2c92360cb810aea2e6a2c9c04b00922d122c6cba3064e0c646e48ba88577034415d44f799ea2dc2177c58d0b25003e6f3800f0cf213dc36982ee8177031c05d8b048d7f2cf45c984fb16f502f606580bc89fb0c7c27e41218242047c08b8b3a8d7b0b4c56046618cc22ca235bcacf1b822c12358c2d3164d1a4e602832317dd1a26436829f110919ae5c782d317c909fe12a827e8cc32f745a684fb178d19765578ac715622afc2fe84fb1581195632a80c301962b0a32acab5018e2e22313c62715c202ec55a42cd97ba0b345f34439882a10e22afc5d90abd194e5f182cd17d519265a482cd1695001e08c80068c8b049408c8b168c7718ec606848b1801) (ReplayFast.packedGroup 6 0x7e45e6431f864a0c6418f8c0b17fe2fdc1ba83d30a410c0e1d7889685d7294465e837b13a90b360fc81c684cf032c603425f94a2049c0928119023e302c5f28b53165a32f40718dcf04ce097c1de83d103cd0a1e0ae8c108443025c0bccbdb07d501ee033807b00fa187a00ec11701ba007407d81b70d2a181c380892717ed05ae1df80a4817702ec6d186b681fb0c0c56d40f38b261c12010c0f302d6119c285850d0cb200842cf85d70bd6111c55e81550956187c7588ec708fd00860b5802108ce142c28685070cb208841438abd0c3e05e4027802300a60fc41f98ca701fa16b41754287888e0884079816b08ce142c286854b0cb212d425580d50c3e05e4763847f059a35b2110c16b08ce152c20782211ada02a4166422182d6119c286822101520602110c0f302d6119c286850b081e18bc20386591d8e11fc3b78053036903ce32c8a9f01e50086010816b88ce141c32c8447074100862ec84670a0e152c32c8287092e12ec0278025004201442238abd1d2e17fc2f98e5704e60d641108219079605aa25dc49708ce143432c80a9088e11f224bca9f02aa057c67d8cf3069d0ff61d783fc88d701740bb445d98ee060c4f58e2e888311ac2a041df866a02040ef8e9e88472bb412a8adc82d73a54211816a879f24f41e7442b809e182a176c5d705d908560608369042910962178c6700bd0ffe08e80dd0c6e0ebc69d43f5855a21821d1c5d707460a621efc425158d0dae22f8890800b00141b54333800a0cca1bdc00506f50f5600285e8879f00146eb4187800a061a1e5c0050a1d0436002810c84fb001413e4377800a11021aec0051d650d2600286b8867f001476642ed800a186a173c0051d490b3e00285e0858b001470d4299800a0fd213fc0051b9903c600280f0849700141bb4243800a090a124c0051c1508960028224846300141ef4201800a0f520f3c0050b5d070e450845d115106be219833e835310c416740d38236034a04cc409013103b62b581ae801f0c7c00740e981d20b9a06cc5d10795006e093801a81af00dc1a440d3837a09fa04dc31b07fd02661e7858280b309340bb401788960d3a002c00505d206a400b816301a5005e2d58201085603b4100842b03ce005c2fc809900a20b1402982ed000a00e4021804f00b21414334868d18de27140298051009e16ac25d84bd1daa092c11887cd0fae1f6406b824914b214ec4e840998136070c215815b02ca0a641f680d901310b1616281cb037e28ba162ca59037a28e206cc201085607d406c42998896070c29785ab02b60a620e1c00505d206a4225842b04023b542d5824b09c60d3a06cca53140e0b145024017885608042d584bb0982005c71e8246802f005c0f380211c9e0804692842b002e001417481a9000a0ba4296851f06ba010c0e14017813608042ce85950856180c41b851f0c52079c00282e90a5a17c41ae80170fe204c4053815d01b110ae04d842b03ce17f42ff8d8702ca125a215c201097613042d585250855125e00284bb154a267c2628a2a885708040f3813b15aa34942fe85ff19f2147c2ca8629000a0ba425d89d31456125c48582371239070e0ae81c28403079c10085fd1db108062938a148387001450a8a8d1456274c4fe8a5b0386080426641e783ce3b640f3842b0b2a16743ef860483cf0014174852d0a3e0d740f3800505d21d1a293c2d51499079e00282e90352079c00282e90a5a147c0ae835c85330a641a745259c7a31fa0f3c1e70bf614bc2d582990a4a0014174851f0982075c6644525889614920f3c4bb0b3a1654300852f0b56147c260829903ce329c292c5ab18fe0d3a28ec3ad124d002e18f800a8a2b076412345098ae214521e6c3cd0dd914162828a050236275a282c119024a277a189c3690625071e0e385b8876709545bf439f864e0c94304435187660e7c1a88b9688e706fc01343f18bae384c1f943d98d3601ca138c27108e50f3e2c8859707e10dae1ec83ce831306241b3836b15fd11ce2e78473023a2c521d9c127076513be1b5836715dd02460488e548817102c20480808123140c048431386320c4a273c5bd0a120bd225fc56b1c5d0c1e2b483070a0638ba0d7c1af0a0a3952259c56b036213ba248c2e905491216291852b0afd11ce13885cf1641071e0de81c7179906160c283e488db075c0cf434f91860d3a227cba117d20b245c542ef88da0bbc227446d85de2ed2235c29f1b25114e043808d15550cce2ec837a83a70ccc0e9444f9776121c5d8443f824603e21f5c2d505922fb21e6c2d50d790ee61158d711a250ede06e8614876704740948b3a873f049408c8b5686ff0c74614437b8b7e359a1b6c6df06010d4608d8b3e869f222414e887c868b0d144ae434b8b2e167c3004349838a15ba1a2cecb176a12345d8433f8b12161a191c3fb160d0b3628582cc8597142c16540c981922e2c0628aba819303240618ac4862f0cd42c242f386620d5a176c00506460c5c53f42e18ac6176a105c20b041a0202165c54b0a0e138405482ca85af152c66042c188620b02167c39b076e1cda166c5071c461382165c35f067e398a160c4510ced0af66ec8af6852f18dc10a869c849b1aa43558697126e34dc0844195849a223c1658892818f031c0ca41f398ba07ca142c1170bb909c608f85c4845314d4114405f80be)) (q (ReplayFast.packedGroup 6 0xc7c113402b8092302c603849f182600045a9802b07b62ffc1b38319009610142238c11009e1204044841516e2054c0528b2d186600d457b80cd071e394437281b7126e1bec04540898092302c0008b5300560f6c1dd808901262dc2052c0b706f9024e603849f18262ffc1b383190902118c386821515ee03446dc8a98811301246058c07093e304c0008b5300560f6c5ff8367088e04f46b4805d85362232015c0491816127c609800116a604c42238c11009e0cbc5b884151ade044c015834d00b700045a980ef14a2016c43c85bf06920fb202dc2a910d501260008b5300922cb46e7844700022d4c0248b2d07f204aa024c3f9088e12d422383f9095600045a9805d025e111c60883af006a1204528810d180e0c940498b711a1e037c6db868b0d1a02241dd8671158e1b446b78113005609441328bcd0092016c337891b037230541f28bbe80b72f34528805b019a07ec6948df3080606b413e8bbf030a039a049cc0700022d4c02e844718220ebc75f809308d2036a02ec44718220ebc5f2805d0149036e61980cc814b08cc07f409380022d4c19783bb025a03ac2408e0908d2301c61985b101490176240868d0d5601745c7826702ed017602e800116a604b45f28089158e111c60883af09021a543808e27182a1a44374803514a2301c19283fd077635bc089809300aa33140e3819704d6093c1368224812712041db8d2880bb2f940448ac701aa00045a9812d088e30441d784810d2a1c047138c150d1619c407b83f900ba0ff41dd832f16e2301c25580cd1be62ffc6b781130cfa00ac1288ced17ee068c0e98bbf08062f32044c6950e021a4433d83f9088e30440008b530902301c25a8325025a0ff46f283bb09ed01ee5b880df158e01ec3478e67081a08b45f2834f03c60ef203dc6790d4a1102039c15b02ca0f7c5b840018002111c044401d82ba2dc2000c00116e2038400e849b094a304c60583bf00e61a6449b867300f62cb40498163158d024e070818b010e364c09f82a30ac101ee0b0801d803a2cb4049818b00f5024e24080010126302c00e8b2d16e2036c5ff815f158e021c04f86790c1a140206dc481000230440498c0b09560074596800f01b62fdc603832b05be302c1928b7109020bac6d9830d15ee0d9473940db980e0c9406d8b70801f301c192811d16e20eec1e08bff02be2b1c0c58087013e19d433f84df0dd60b8c1c7839517ee0d941d684fd001e0b6c6658c14812700745968c1100022dc4070849f18261054181807b82be2b1a00ecc1100022dc4603801d075e302c24f8c1300f62ffc1b383c31c061b3431b407b982200045b880e1003a0ebc605849f182610541818ac701aa04e407b80930902137403d83bb0c6e1a6435d8143087501ee16f833101da0c4200ec00116e2304408b80e1180e120407d86910cf6093460584ab064a24a41e08bff1bca2b1c06a8df3019a01ec00e42e39b5e148457b80cd1bfd093608b800116e2038407d86950e12120424f843918250006000816b82a62cb2000c00115ee05ac08b80dd064100060b58c07090205546198ac706ca054c0c58b2d022e03740008bff06320e3c73e80fa80030554619837100022fdc195815706b505ae0008bf702a62cb40ab8c11075e302c24f833102d60554619833d06b60a6a0b5c153165a055c60883af1816127c6098c0715ee03341b18bff00022fdc0a98b2d02ae30441d78c0b0662127c16f816b07760b8c6ea416b82a62cb457b86370d3224dc6f5824c80030ba40a980011d461294049400182a62cb406e8117180e12041e58155158e062c0008c1109361294609816b18150f2e1b28c3315ee0c8612682d99a8237aa126c155158d022604484b4811737ac5634089971e04646088c070962087c35486ab0d2e24dc346832116e2022457b8deb158e056459680dd00da367c6d0822d046e09445f28bbf02760a32044c1191822087c35786e90d561aec49b80cb0902293c525831f079634a45638da3049a027c11383950776022c04480130aae14fc28d847f0eaa104c0a782d908760a9c44543cb863e0464608821f0d5e1ba40658481076f0d941c74321971e04642408df7158e2e3c08c8c11180e087c35786e90d52137c06584b109020c841b2838f1a260c7c57b4321971e12042998d2915ed0c0e0c580871a56027a175c4ab02562d4c60583bb08d2301c25a832505d6054c5ff8b7101c201cc34c869d126e085457b8e931a52020c56382498316027a095ca5101c604ac4ea85bf060632f410c8248860727542e185bf0256038c02784af02a6325450b821909520d02175cc07064a0f9c5a983bb090230441818b2d02a60bac5b88bf701b70eb406d4303875e0eda175c32b180e0c941f38b53023a011c02983bb02a62dc407080730d2e057c30f8ac7036e357a15ecc11158e049c24780c302ee1aac15e8bf700b22d4c65e8dcf0bca0f8417542bd86420eb43514059824e2b1c06181770d5a18342808bff0d52137c19582df00b20eec2908db306ca0af202cc127158e030c02c409d9822302c0938c1306062d4c1df83ff165a056456380c3049a0272181cc111816123c52880eb06062cb40ac8cbd1b9e04ac56385e50776030c00d831b17fe0f8c1bd8104860705c42578c111816123c18141ab83561aa21dec22d046e11b45df43a1837e) (q (ReplayFast.packedGroup 6 0x52c25c4003800229440b880091816002c0398003085e05bc0ee83568007304422180731822006c5a980091816000c5b8815b165a04ec603800b158e030c12f8001002a122c0bb81ab062e102445680130b1d00566088c13002a301c0398009181617fc60a832700362d4c0018b7102b62cb40058ac7018600cc12f800108f211ec1dd83d306ca18dc5ff82970d3a2bdc01383a107d500560398c1100362d4c0048c0b00062dc40ad8b2d00162b1c12f801700260eec00a401780e630440048c0b182617fc2c28c1500362d4c0018b7102b62cb45278a4b1132229c1cd8cdd0e0e005c1dd83d30ac22ffc7418239045e22dc26c8726802f161460a807300362d4c0238009181604ec0058ac70186097c00084111ab611dc198832d060e17b45fb88b70c8e035c0738bbf04c2117200ac0dd0212158434c82a912c9002e005800316e2053c07a400b80163044000875100bd002e00e8003800601cc00d8b5301c2011c0048c0b0276005c133825f000217fc60a805b002a05441dd893102121a743438137177e075c3178af7011a1be46938d1b08260b040058c12802b005c0398009181617fc02d8c150006006c5a98047002a099c12f8331065a2fdc5ff803902ca2cb41da83ab00962bdc694836507d60e840fc806306da2f32025c00918160cc45fb8039065a2ffc603801b16a60384023827704ce097c5278a4b011602c46e1836905920f143428d390db6085c180825a803700246058a510095005e0048c0b000229445638061026a01645a9801b17ca024c00b8410812700246058315066a301c2be8c14803729440048c0b00c201645a980e1158e097c049807f062a0cd4196801b180e30540838dfb038a06fc1288bbf08ba2f32049c0091816000400b815080c304f40b88166809704c42f685f7079e0b9c1e88348802f038412f83bb0036042200ac267000604f40048c0b04be05c45288c11002a2b1c0b4805916a60384043809f0cea37dc3508431028100563a8801715ee023402a8c1104ce000c09e80091816097c000805f084a104c12980a7074e0e947268ec900622d4c0bf80e10df20ee411583650d4e19cc6ea86ab17fe05dc17d84370f1a005200bcc11027a097c0008d2906ca0cf43a8805f0852301c30b804a8007099c0018c110002185c44b40038006059452880091816000c02c8b5301c2005c5634059826a373c65e80e313aa285c1e8837a8037018434c4017832219d422586a111360a842a04003965a037c64b80031826122c603400382e22cb406f8d3d0d16137c34b86a10d2200d40048c0b180e005c00d8003010e02345638af7019e013418f827507d6025c0db813b0742020419a8c1480370024605825f000204fc0a0841300162bdc23b837517fe015c00d809316a609e40d286d10599006e13d82b317ca2fb41d085ff1829005e0048c0b07760f5c69a8b528017002460580011b8602bc5ff83651c3d00261338017165a00245b880df0016304424783af192d002e00b8b2d00122dc40b8801b1b02059c1a98bf6801300241438073002e2cb4133848f075e374c04e400980e6301c5638017165a0024249800b07d62fdc5ed805916a502760bc8b52802f002400b80a516e1005e004826707f2097c000813d002e304415e848f04d21dfc35687510c1a14745fb842501520d542cf8e1306960de42688392802f097c0b88001002e05945638d7f007602741208096813b35fc154887a802f05c40b28017012e2b1c1f5809d04822d4c01d80e11b2a219c33c83fb07b1005e0b28ac707d6097c0b88097026602745a980e1002e0a3c2a086a50d4e1a6c33d81071b2a0944146803a814b056c0ac82bc80c324dc3398060813b038c703407382e2025a030c0c30881006e2498c06801300241dd8c13077e2d4c244817100362b1c0528b711d7e025a00dcc130912097c00483bb04ce05dc355868d077e2d4c6e78b2d07f2006c5b88d3d1a1e3a8c1a98c108037057404e400987f2304c2448001113e02dc12f8171019601cc5a9800904422dc2004c26707f20294563801b00c20022052c25f1bed01ce03980a481971a7c34b87010d5211ac20040b798260004608809d028a37845b840a58c6e2cb2049c1191a29022e045832d17fd022e0468331180e2fdc6e182dd0cbd022657b83651a2603346034085877e121c008400986a605946038bf71d462cb40658bf100110176043830e80b730541938c06809300ac5a980e101ba05ac5b8402b80020aec57b812d000205f405c80d5158e02146a98dea800300045a9802b00b6302c0918b2d01c604a45f28049022a111c08285c3047a381c14a834080b700ac0008b5314a2016c5c78125023e2f9459680e3011200ac02d8b8f024a2f940008b53023e2cb4071826307d5016e2238c1100922dc424f8c13082a301c0008b5300b635a41ed8bff06ce017202dc049088e30445b88c13082a00ac08a800116a6043c08980ef084e016a024c08b00922e3a045c25f005502261ee83d104850126015800116a6054c05b8155165a2bdc5638123181637146098ddb180d00ae0008b530092302c0448b711b8a111c01584b08113111c0158b8f0092302c0008b530902301c2588df707ae2b1c04483650262043c694802d1baa16c2044c44700562e3c6088c07043e1aa426f8481019612c46898af70097) (ReplayFast.packedGroup 6 0x11240d48495109a0ba40d9404980761b3c0158793004e012402988210866162c4128809003231942e38822809300ac36780270f26117c0298051009e10ac024842f0b1217e42eb85fd1c663b041cb85ad0a2209cc2e585c70fd5012602680530d9e009c015803b082608fc00a403b8d9e00ac3c9802700a6013c01d8e2b00a601342238015086a202201dc6cf00561e4c48185c90ee500e6217817280571b3c0158792806f110c0b9402b8ef638dc0a78360804f0134029837d0edd0096028804d09b62bac1b48bd4803b014c0268c39161e0da4624401b8baa184a00bc82507f6205a008c01117f900560c48b0a80232bd41b48c02801f0cf41bb400d8b7e09fc755400b8d12002c2a6800c801722c400788ad0d9e002a007c1cf115e0ab4436400d915e3a24465400b8c62002c67c887e801722c445788970b661dfc15b8519085e135c02f4009801e0a8400782ad001a002c572800902aa335c3d1400f80162b94004800d02c6170c0aa800f19ae1fe2007c29f00162b94004800d02c6170c3e2400d80162b94004815f15ae0144576804f15ba00342768ae700d2008c0cf400d80162b94004815f15ae003c57d802308da2b9c46e8237055a1f72004c00b15ca00240a98adf08a62aac0078afb00a22bb4006822d04820284573400d98de0026555800f15f6014c580805115da013c56e806700462b5c0068ae70012004449781a318ea2c4c26d828d0bc61f6415588528023009403582f715ae013c56e822d00da1a44387805115da0034573811700162b940298b0100d2015426184cf162606fc26d831d0a6213e400085731d5100260278add00a22bb4555800d15ce01940118069001208b400881eb03420004336820e8013013c56e805115da00345738009125d00460278add155601b4348867b017500360f684ec8013013c56e802300d2130c00480148017008c034800d002a002c56b800d18dd002e0288aed037200dc0278add0232014c580800b002e1a42006c0bd045a013c56e801115ae01b434886d5006a04640078afb00a62c040288aed004a11cc589801b15ce34fc57e801d09860034109401d8046052200dc22d009e2b740088ad700da1a4401a811900a62c040288aed0372005e02b8b04802308b40078afb00a22bb41208ae7017a004455581ed117e1ad433c80a2802302f40288aed001e2bec1208ae7037200dc0278add0232014c580805502ca2c3458283190129003e028804f15ba108c00880170036003c56b401b803a006c555801100a2013c2118aed037a2b7408d80531602019c02a815302c22b7c586805d01c22c44085869705a20004669849f160a2c241928d5e803b057c00dc2d315c900460088017845a008c0348c6f15ae08d400ac19f15cd0046008804f15ba014457680150d96034a00ac05316022c1418c8051009e108c3b08add07862c441e08b0915da06f408d805500ae3314572849f0fd20e241c687e305c21fb2008cb0500a62c04027805104ee2b741e18b1107822c2457681bd0236176406982730d9608643af805715ca127c17f400f8e5a0a12006c3b10bfe2c22005c23700d900260f682370019000e15482ab10e900060018b8f00562d4c0048c0b023a01240058b2d001e304c00883c117fe005460883af00022dc40aa8529158e0b6457b400180062e3c0158b530012302c08e804900162cb400a8c11075e03ec34586a109be00441e08bff0776003c6098001002e11dc20981410456020c7498af6802b000c5c7802b16a60024605801107822ffc0078c1302ae2dc400d8017002a1a0a00dc003171e058c563815716e2021c0158b530012302c00883c117fe0eec0078c1300162cb4024811d000211dc29084131d46050470680fa802f0dd4044401580062e3c0b18ac702ae2dc40058b2d00920024605868d0ce610fc14e85408023002c5968003171e01240048c0b00562d4c00086370ac20ffc34c8c1102ae24dc346867302c62dc4563840d0a822f9415182590a6e2bda007c00b165a00246058003171e00ac5a983bf07fe30440ab8b71010a301a005cc0700062e3c0a98b7102c230440048c0b00562d4c24680850022003c6094009801230440018b8f02c62b1c0ab8b7102c22cb40058be5081a1a4433d868b0d4201240c584408017000c5c780091822058c0ab802b16a600040b08b2d022e31e405c844b00f5002600a8003171e00040058009180e120c609801707a6006c57b85b11c7d006e0018b8f0002377a00bc003171e00540008c79000201d200acbe500062e3c0158b530002005459682330a7639a427d869104762f3433d8017158e035474340179bd607e457b401580062e3c0248be5002a00ac5a9811b027200040af8153158e2dc404384110776042434c8937049100560018b8f00562d4c08d800906620cd41968049180e2fdc60a8bff03960dcc596815f02a62b1c5b880c708620c0a004c0010efe000c5c7813900562d4c0048be5002a03540af8b2d046639a427d887b04a22f3412281df174a31dc0e68c9b0b4213742744015885e000c5c780011aba2374457886d055e0a9c43d888507ee054c65a400b80162b1a004c42f00062e3c0008a510012002c1ab81dd02d9002e06a8c78801300043bf842f00062e3c528815505e60d5c08088af10da0a9c01d82af110a17fc0c3887b028e)))) (q (q (ReplayFast.packedGroup 6 0xab400688c9086a231a006c0b719f2003405b8031085e004e66b81470c3a16fc03a82e70436004c1fb815302b212c4256805306ae179c090829880270a24024817b02aa00ec00d83570e56181c178801307a9003605b8cf919ae051c03a821b0b7e00843108623085e00c430e82ad089a00341fb87530512063c431802f02aa02a400d8015003a139c1ea85fb017221bc06188e104621d646438336805f063c0b7835700760ba402e82f510de132c38c8c5b11c221da006c0b719f2268403a80210c42188c217803105560ab4006824119ae05640a9844d028e052c30e85bf05ce0ac40f0821b10c60d5c174802f0bae101c004823109662af40bf818d007e17ec0d381f9004e0144022886f0172172c47087590eae1d6c2d286c70cca132c26381c503261acc01c81f1017d00e6361866904ba0534104402f83e604841ea8abc801b02dc67c8cd702b2054c0a3814b0c3a16fc03a82e703c2086c2178031055a091c00681b70332075401c8073004a025c1e6849d06a219543228971073e03ca006c21b048e18746ab835700ba009c00681a112ee139423f81e9005e164c1c180651cae0c541e686550b820d4438240b5828e3912056c0b51771022658680ad15a1021604282ad10e501461cf808900a230fa063c5d30ca2199a03fc58f00fd030e2d683a91c3a31fa018c443006202da060c357004e150a020c6cf0081019e3678066817b1b3c14040bb8d9e255205cc6cf188d000e3678002816f1b3c1a040b18d9e237a057c6cf1299029e3678790814b1b3c3c640a38d9e196a050c6cf1141027e3678890813b1b3c440409b8d9e22a204cc6cf11350256367888881271b3c45c40918d9e21f2047c6cf10e9023636788b2811703144904089864e0ca41bf4087844639ba042c6cf1179020e36788c0810301e4188407f88f22eea03ec3d5174901de20b8639116d01362758a3b03620c22020c8a906d62302008c01109de0102024c4ad0bfa12c200bc50300fa01e42b584bf009a0c140d88016807301fc03b8549002a00e428a4035822e00d201bc2d70092040c042820d006d01960fa89a08093086c149821b18e2268430e829100922af40408065083e0b1423d408181020126041821b174a2f6c2df861d0276080404c80488107020c10d8ba50bfe0216242835c81072af40fb808185de2af4005407b82a610f40eb8ba480eb0a2c08183f680e707440e6824680d7076c2164035808e00d447f406996ca2f5c12a8c1e80cf070c4604065868a12d4005405186360142031c14b002d0186047811080bf049c6de405d83b2133c70e8d3e80b718b4107405785320dec16140558a9e003a029c4071a1901461928329185d013e24c84a709463432004c0090745013600480908097002420540498012082a021c009059500ee004861e807300241c9403780121382018c00909ad00ae00484c8804f002425c4025801208a2011c00903c90076004847c803700240c04017801200c200ac0090101004e1f783a88013004c004878b00ca01a41078001040a1d8a004c015003600243818053009a005c40281750b020b3c15a87f28013006c00a85730026014c0268009184e309418c8023003a2cba011c023045a00540098c2700a6309418c804d001203040278b5f003615cc03686910dd20e42011c0150026309c0298c25009a0024060805117a6013c5af85730086008c0348c6f165e00d408b83130372067c5e0401d81820e4437186e509be24dc6898deb16e60564566401b802a004c026800900a6006c381806700ca01a40358dd102ea160416782b50ed5006e61383691849005600a806700ca01a40358dd100360a7c3b1401b857e1daa00ac01300a6013400a81b5004d0056318801311ba008400a8631004200dc01c82b100a600642268ec7003600743aa8ccd14ca200200ec01d0cc616cc39485450f65006e15687ca8027004c1568762802f05d431540138f26004c326844b02e5005640c885f00a6006442985c7106a3b1c4018633006e20ba009c013002a240c24e86570cb21e2c3c9853d089a33343ac870b19a2156400b8579007a006c38d844d0f561eb4232802a80371e9c101805300a201342844017802e0ae40124017889a005c00d84650a7a0074015c445055a1eca012c2ad0f4d006e15687ac802f13cc27882ab002e39e4666875919a2156c17e87570036007615687aa80370364156879c802f008c03487d70b7a153c0cf84d2802b006c3c3401380561944026805306fa1dbc01580130016159c029877b0f0e0fa43bb845505fa30b41c3864f0f15004e00984510015004e01585670d9e014c026803b00262c1c00a8387185a0b042fc8813004a007200ace1910b217e440b85b3088a11240d4853909222112009c6cf0056004c01d8053009e0fe41f780150c9e209200ac053009a1b3c02783f907de209c21980150056159c41180fd070e14f46168445004a026c00e89170bf605840ff401380760134029804f01fa0eec00b838700260b1c61640178076005c2198e1910b1005e1ce83bb0ace1bbc38386f50c9e213c17e85cd002e0f1a01dc8351c32225c0f7883280571b3c013802b0f2600ec024804b035e172444b404b88b620ec1dd806700a6013403584110646207a024c03b0d9e00ac3c98027009220ec4148451086610ac1fc881f0b66) (ReplayFast.packedGroup 5 0xc0488033033600c401280b68073005c15b8cad084215740038031068e02bc0068017056e108431a806700820c2c04940378ae602f201ac573196100ce037808480330064042402180420212018c2cf010900be1628084805715cc362401f8a96021200ec5470109003e00780068037051c0314017801a020a00ac005011d004e05d851700810036006808f01220a7c7448094801b0aa40474007813e001600d80b7000e003400980a3000a01d430e85d9050633cc6718ce70abe016419a8087082200ac0a58008800b02dc4d080b7001a335c0a582ad055600c400380130146187403a85bf05ce086c05880150012175c0f08057072e00140ad815302b202b45dc8e9905aa06340f88000800b02dc0068cd702960ab41558031000e004c051861d00ea16fc173821b027a02c400a80090bae051c48c83f70ea60a240c7819b10de1cfc340874509e232dc62d8601009a012c19f8005002e06542b8833d01660e1200bc41900ee22aa00ac21d08f2314c5b4815702ba056c03f8ad3166e046466f80dd19fa03e2009c031016e006c009854b00ea1874199828319e60fb400a81e300560094074812106b1005630e83330296056c0ac804301820bcc73c4013855a02dc006801b0a9601d42df80070062187443189a1001e0d7466b82e7032a11ec19c8343004a04f40a3801f006e02c400985fb004e21bc39f8745196e316c20d88e11155004e10d83f7048e056c0c18068801b0aac15688611d1202da003c0b7018e02dc018801b005e00342408015009e001c2508cf90025001e05b821b002e33e40038cd6802f0a24035801c800f02dc30e85bf00ea0b9c05a821b00620aac156800702b21c5c1fb875300fa17ec2fe818f04e2005c16a8b2b169e303c604806d01ba0ca438f869517e61c0409083bb0801005e1558b4117162c8c5db8bb300da03740e483290e3e1a4401a874d0e1e081a003c61d0b7e01d41738863002e032400382d516822aec36c8047006617ec2fe8e99176e2ecc5bc8c8906520474334808b0d660702003c0c9089e2b145c58b4f05a604645ef80070bf617f474c8af3181e30245de81f9065211645e44017829602d410d861d041e01944d0807903e2005c01d82d300722b2a01dcb9907662d0201cc2d316b2001c57c40178bf603041ea4015816e006c017800d05560ab400a8447015a2ee414482d50002019438b8088802b00bc03a821b0b7e18740bd81e119f232d4173814b028e055c0a9815500f62d9c59a805b15a20054023811700020c5400b80c50b4617d40dd8bd8805f196401b89a103c2007c65a401d8db20b4c631401b85560fd2006c0310556)) (q (ReplayFast.packedGroup 4 0x86c00f80390eaa32cc006800b0bae0bb4011809b005e1cdc003400d80120082001c0030121002604c809d0002023400b85cb056e32ac3aa86110012024423882110eae12dc05b846f0732026c47280a08013005c04e85cb056e32ac3ac870b000202340068093001213c401e8014801b154c00a4009816e335c30e85d50b7e03c410d81e70ad612fc72a82e50362018a000c01d011e005c04e85cb056e081429f807109e2006c0008c771a89000604e800d002e172c15b801d19561d64047801b01261554385857b040a14fc03884f10eaa32cc37082a9012202dc0128027000e0e1c00584e70a9e35140098099033600040158e7f01360cec1cd841c8003005c0068007070e002c009838b09ea0c9c1028555014e029400080370012039400884db093a12845fd805f170d002600380ab1a5201841af800906720dbc050402780aa02da012c09d002e172c15b801d011e081429f807109e20aa40488025005200b40134025813a005c2e582b7003a023c00d82a9012216fc102853f00e213c40128571016e078410d861d006200cc1958382806716fc15284d50a4600d40ce838104de08c404040318ae207f42a7824a804b1664735401b811e02dc15480910436187428985d508c20b9427f808f0552024405b81b10036335a00ec0b7003a) (q (ReplayFast.packedGroup 1 0xc0508399002e0adc2e58611003e00e43ab86f50e4e008400583fb08ae32941e482f904ae00640498475001d000e04c8009016e187404e80030b7e) (ReplayFast.packedGroup 0 0x2808f00020a7c67c80948003027405b8001011a12dc00480990b6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19630 : (runProg 6 (evenMask 217) (s19630,get4 s19630 0) p19630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1181 87),Z6298,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2267 u60 60),(R Z7674 u104 104),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u68 Z174 68),(R (R Z4964 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1423,(R Z6650 u64 64),Z1423,Z1423⟩,Z2454,Z3382⟩,⟨⟨(R u78 Z472 78),(R Z5185 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1788,(R Z7021 u64 64),Z1788,Z1788⟩,(R u124 Z2697 124),Z3732⟩,⟨⟨(R u1 Z814 1),Z5862,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2027 u104 104),Z7423,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z2908 u104 104),(R (R Z4100 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1274 121),Z6374,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,(R Z7729 u64 64),Z2334,Z2334⟩,(R u30 Z3177 30)⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z5027 u15 15) u79 79),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z6706 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2490,Z3441⟩,⟨⟨(R u4 Z560 4),Z5410,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1833 4),Z7077,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2739 117),Z3782⟩,⟨⟨(R Z913 u86 86),(R Z6028 u64 64),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u121 Z2123 121),Z7457,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2938 121),(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4677,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1328,Z6466,Z1328,Z1328⟩,⟨(R u102 Z2382 102),(R (R Z7836 u64 64) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3245⟩,⟨⟨(R u4 Z341 4),(R (R Z5056 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1597 87),Z6818,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u121 (R u117 Z2551 117) 121),Z3506⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5709 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7198,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u53 Z2758 53),Z3866⟩,⟨⟨(R u4 Z982 4),Z6114,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2198,(R Z7538 u64 64),Z2198,Z2198⟩,(R u121 Z2977 121),(R Z4175 u86 86)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1372,(R Z6578 u104 104),Z1372,Z1372⟩,Z2418,Z3323⟩,⟨⟨(R u1 Z398 1),(R (R Z5150 u86 86) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),Z6934,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2639,Z3684⟩,⟨⟨(R u78 Z691 78),Z5794,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u102 Z1975 102),Z7275,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u117 Z2834 117),Z3914⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z6202,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2228,Z7640,Z2228,Z2228⟩,(R u121 Z3039 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4556 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1205 u23 23),Z6318,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u124 Z2276 124),Z7678,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u1 Z181 1),(R (R Z4977 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u124 Z1435 124),(R Z6662 u104 104),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2461,Z3390⟩,⟨⟨(R Z515 u15 15),Z5329,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1805,(R Z7030 u64 64),Z1805,Z1805⟩,(R u124 Z2706 124),Z3743⟩,⟨⟨(R u65 Z851 65),Z5954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2039,(R Z7428 u104 104),Z2039,Z2039⟩,(R u57 Z2914 57),(R (R Z4106 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),Z6394,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2345,(R Z7818 u104 104),Z2345,Z2345⟩,(R Z3206 u94 94)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z5034 u15 15) u79 79),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6719,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,Z2499,Z3469⟩,⟨⟨(R u4 Z566 4),Z5492,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1838 4),(R Z7112 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2743 117),Z3797⟩,⟨⟨(R Z938 u23 23),Z6054,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2131 u106 106),Z7472,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2942 121),(R (R Z4149 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4689,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1337 u94 94),Z6486,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u78 Z2390 78),(R Z7840 u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3260⟩,⟨⟨(R u4 Z351 4),(R Z5080 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6830,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2582,Z3581⟩,⟨⟨(R u78 Z632 78),Z5726,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u117 Z1913 117),Z7227,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2781 117),Z3875⟩,⟨⟨(R u4 Z989 4),Z6142,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2212,Z7574,Z2212,Z2212⟩,(R u57 Z3011 57),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1381,(R Z6606 u104 104),Z1381,Z1381⟩,Z2432,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z5157 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,Z6959,Z1712,Z1712⟩,Z2660,Z3692⟩,⟨⟨(R u78 Z700 78),Z5821,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1984,(R Z7291 u64 64),Z1984,Z1984⟩,(R u117 Z2844 117),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨Z1088,Z6226,Z1088,Z1088⟩,⟨Z2234,Z7656,Z2234,Z2234⟩,(R u124 Z3085 124),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4567 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),Z6334,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2290 u106 106),(R Z7684 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z5010 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1487,Z6674,Z1487,Z1487⟩,Z2469,Z3417⟩,⟨⟨Z543,Z5368,Z543,Z543⟩,⟨Z1815,(R Z7035 u64 64),Z1815,Z1815⟩,(R u53 Z2721 53),Z3757⟩,⟨⟨Z882,Z5982,Z882,Z882⟩,⟨(R Z2053 u38 38),Z7435,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2930 121),(R (R Z4115 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4648,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1299 30),Z6418,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2349,(R (R Z7822 u64 64) u104 104),Z2349,Z2349⟩,Z3211⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z5041 u15 15) u79 79),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1553,Z6752,Z1553,Z1553⟩,(R Z2504 u104 104),Z3475⟩,⟨⟨(R u68 Z581 68),Z5557,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1859 68),Z7155,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2749 117),Z3826⟩,⟨⟨(R u87 Z956 87),Z6082,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2151,(R (R Z7478 u64 64) u104 104),Z2151,Z2151⟩,(R u57 Z2951 57),(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4701,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1341,(R Z6492 u64 64),Z1341,Z1341⟩,⟨Z2403,Z7849,Z2403,Z2403⟩,(R u124 Z3296 124)⟩,⟨⟨(R u68 Z365 68),(R Z5109 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z6880 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2607,Z3633⟩,⟨⟨(R Z651 u79 79),Z5742,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u102 Z1959 102),Z7235,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u117 (R u102 Z2787 102) 117),Z3880⟩,⟨⟨(R u68 Z1004 68),Z6162,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2219,(R Z7587 u64 64),Z2219,Z2219⟩,(R u57 Z3015 57),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1390,Z6622,Z1390,Z1390⟩,Z2439,Z3357⟩,⟨⟨(R u65 Z430 65),(R Z5167 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u102 Z1739 102),(R Z6976 u104 104),(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2666,Z3712⟩,⟨⟨Z758,Z5845,Z758,Z758⟩,⟨Z2016,(R Z7342 u64 64),Z2016,Z2016⟩,(R u117 (R u87 Z2848 87) 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u87 Z1160 87),Z6246,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2238,Z7662,Z2238,Z2238⟩,(R u124 Z3091 124),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4584 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1265 121),Z6350,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2318,Z7703,Z2318,Z2318⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z225,(R (R (R Z5017 u15 15) u79 79) u106 106),Z225,Z225⟩,⟨(R Z1498 u94 94),(R Z6688 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2483,Z3424⟩,⟨⟨(R u4 Z551 4),Z5401,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1825 4),Z7048,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2731 53),Z3775⟩,⟨⟨Z892,(R Z6006 u104 104),Z892,Z892⟩,⟨(R u57 Z2086 57),Z7440,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2934 121),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4670,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1307 30),Z6442,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R Z2370 u14 14) u38 38),Z7830,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,(R Z3235 u64 64)⟩,⟨⟨Z334,(R (R Z5049 u15 15) u79 79),Z334,Z334⟩,⟨Z1566,(R Z6787 u104 104),Z1566,Z1566⟩,(R u57 (R u53 Z2518 53) 57),Z3495⟩,⟨⟨(R u68 Z590 68),Z5575,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1871,Z7190,Z1871,Z1871⟩,Z2753,Z3835⟩,⟨⟨(R u4 Z973 4),(R Z6098 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2161,(R Z7485 u64 64),Z2161,Z2161⟩,(R u57 Z2956 57),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4716,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1358,Z6526,Z1358,Z1358⟩,Z2409,(R u124 Z3307 124)⟩,⟨⟨(R u68 Z377 68),(R Z5142 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6910,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2621,Z3642⟩,⟨⟨(R u78 Z683 78),(R Z5778 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7244,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u53 Z2817 53),Z3884⟩,⟨⟨(R u68 Z1012 68),Z6178,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2223,(R Z7629 u64 64),Z2223,Z2223⟩,(R u124 (R u121 Z3029 121) 124),Z4296⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4944 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1395 32),Z6634,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2450 u79 79),Z3375⟩,⟨⟨(R Z461 u14 14),(R Z5177 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1765,Z6988,Z1765,Z1765⟩,Z2689,Z3725⟩,⟨⟨(R u78 Z797 78),Z5853,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z2023,Z7407,Z2023,Z2023⟩,(R Z2881 u64 64),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨(R u87 Z1172 87),Z6274,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2242,(R Z7667 u104 104),Z2242,Z2242⟩,(R u124 Z3095 124),Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4548,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1182,Z6302,Z1182,Z1182⟩,⟨(R Z2268 u60 60),(R Z7675 u104 104),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3100 124)⟩,⟨⟨Z175,(R (R (R Z4969 u15 15) u79 79) u106 106),Z175,Z175⟩,⟨(R u124 Z1424 124),(R Z6652 u64 64),(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2456,Z3384⟩,⟨⟨(R u78 Z478 78),(R Z5186 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1790,(R Z7023 u104 104),Z1790,Z1790⟩,(R u124 Z2700 124),Z3733⟩,⟨⟨(R u65 Z840 65),Z5864,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2028 u104 104),Z7425,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z2909 u104 104),(R (R Z4101 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4604,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1276 121),(R Z6378 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z7730,Z2336,Z2336⟩,(R u30 Z3178 30)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z5028 u15 15) u79 79),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u30 Z1505 30),(R Z6708 u64 64),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2492,Z3443⟩,⟨⟨(R u4 Z561 4),Z5413,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1834 4),Z7078,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2740 117),Z3786⟩,⟨⟨Z914,Z6030,Z914,Z914⟩,⟨(R u121 Z2125 121),(R Z7462 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2939 121),(R Z4136 u86 86)⟩⟩,⟨⟨⟨Z88,Z4678,Z88,Z88⟩,⟨Z1330,(R Z6470 u104 104),Z1330,Z1330⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z7837 u104 104),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3247⟩,⟨⟨(R u4 Z345 4),(R Z5074 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6823 u104 104),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2560,Z3546⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5712 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z7200,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u53 Z2760 53),Z3868⟩,⟨⟨(R u4 Z984 4),Z6122,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2207,Z7567,Z2207,Z2207⟩,(R u121 Z2979 121),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4906 u15 15) u79 79) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1373,Z6594,Z1373,Z1373⟩,(R Z2423 u15 15),Z3331⟩,⟨⟨(R u65 Z415 65),(R (R Z5152 u86 86) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),Z6943,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,Z3689⟩,⟨⟨(R u78 Z693 78),Z5800,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7280 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u117 Z2835 117),(R (R (R Z4052 u15 15) u79 79) u86 86)⟩,⟨⟨(R u117 Z1067 117),Z6206,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2230,Z7641,Z2230,Z2230⟩,(R u121 Z3040 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4560 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1215 87),Z6322,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u124 Z2278 124),(R Z7681 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u1 Z182 1),(R (R Z4978 u15 15) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u124 Z1436 124),(R Z6666 u104 104),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2463,Z3412⟩,⟨⟨Z517,Z5334,Z517,Z517⟩,⟨Z1808,Z7031,Z1808,Z1808⟩,(R u124 Z2709 124),Z3749⟩,⟨⟨(R u65 Z854 65),Z5958,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2040,Z7430,Z2040,Z2040⟩,(R u57 Z2917 57),(R (R Z4108 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4624,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1282,(R Z6398 u64 64),Z1282,Z1282⟩,⟨Z2346,(R Z7819 u104 104),Z2346,Z2346⟩,(R Z3207 u94 94)⟩,⟨⟨Z281,(R (R Z5035 u15 15) u79 79),Z281,Z281⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z6730 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R Z2501 u104 104),Z3470⟩,⟨⟨(R u68 Z574 68),Z5534,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1848 68),Z7114,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2744 117),Z3799⟩,⟨⟨(R Z940 u23 23),Z6070,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2145,(R Z7475 u104 104),Z2145,Z2145⟩,(R u121 Z2943 121),(R (R Z4152 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4690,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1338,(R Z6489 u64 64),Z1338,Z1338⟩,⟨(R u102 (R u78 Z2394 78) 102),(R (R Z7841 u64 64) u104 104),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3263⟩,⟨⟨(R u4 Z352 4),(R Z5081 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1611 32),Z6835,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2585,Z3585⟩,⟨⟨(R u78 Z633 78),Z5730,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u117 Z1914 117),Z7229,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u102 Z2782 102) 117),Z3876⟩,⟨⟨(R u4 Z990 4),(R Z6146 u104 104),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2215,Z7576,Z2215,Z2215⟩,(R u57 Z3012 57),(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1384,Z6610,Z1384,Z1384⟩,Z2433,Z3352⟩,⟨⟨(R u65 Z424 65),(R Z5158 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u38 38),Z6968,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2661,Z3696⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5823,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1986,(R Z7301 u104 104),Z1986,Z1986⟩,(R u117 (R u87 Z2845 87) 117),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u30 Z1090 30),(R Z6232 u64 64),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2235,Z7658,Z2235,Z2235⟩,(R u124 Z3086 124),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4572 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),Z6342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7686 u64 64),Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z5011 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1495 u94 94),Z6678,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2472,Z3418⟩,⟨⟨(R Z544 u79 79),Z5371,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1816,(R Z7036 u64 64),Z1816,Z1816⟩,(R u53 Z2724 53),Z3758⟩,⟨⟨Z885,Z5986,Z885,Z885⟩,⟨Z2055,Z7436,Z2055,Z2055⟩,(R u121 Z2931 121),(R (R Z4116 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4660,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u30 Z1300 30),Z6422,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2351,Z7824,Z2351,Z2351⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z317 87),(R (R Z5045 u15 15) u79 79),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u32 Z1554 32),Z6767,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2505 u104 104),Z3489⟩,⟨⟨(R u68 Z586 68),Z5559,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1860 68),(R Z7160 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2750 117),Z3827⟩,⟨⟨(R u87 Z961 87),Z6086,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2154,Z7479,Z2154,Z2154⟩,(R u57 Z2952 57),(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4704,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1347,Z6498,Z1347,Z1347⟩,⟨Z2404,(R Z7850 u64 64),Z2404,Z2404⟩,Z3298⟩,⟨⟨(R u68 Z366 68),(R Z5113 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z6882 u64 64),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2608,Z3635⟩,⟨⟨(R u78 Z679 78),Z5745,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u102 Z1968 102),(R Z7237 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u53 Z2807 53),Z3881⟩,⟨⟨(R u68 Z1006 68),(R Z6166 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2220,(R Z7604 u64 64),Z2220,Z2220⟩,(R u124 (R u121 Z3026 121) 124),Z4290⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1391,(R Z6626 u64 64),Z1391,Z1391⟩,Z2441,Z3359⟩,⟨⟨(R u65 Z431 65),(R Z5170 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1744 102),Z6978,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2667,Z3713⟩,⟨⟨(R u32 Z777 32),Z5846,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2018,(R Z7369 u64 64),Z2018,Z2018⟩,Z2859,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u87 Z1161 87),Z6262,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2239,Z7663,Z2239,Z2239⟩,(R u124 Z3092 124),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4585 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1268 121),Z6354,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2319,(R Z7719 u104 104),Z2319,Z2319⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z228,(R (R (R Z5019 u15 15) u79 79) u106 106),Z228,Z228⟩,⟨Z1499,Z6694,Z1499,Z1499⟩,Z2484,Z3425⟩,⟨⟨(R u4 Z554 4),Z5402,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1827 4),Z7070,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2736 53),Z3776⟩,⟨⟨Z899,Z6010,Z899,Z899⟩,⟨(R u57 Z2089 57),Z7442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2935 121),(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4672,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1316,(R Z6448 u64 64),Z1316,Z1316⟩,⟨(R (R Z2372 u14 14) u38 38),(R Z7831 u64 64),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,Z3237⟩,⟨⟨(R u4 Z335 4),(R (R Z5050 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1590 87),Z6789,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u121 (R u117 Z2538 117) 121),Z3498⟩,⟨⟨(R u68 Z592 68),Z5579,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u53 Z1885 53),Z7191,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2754 53),Z3837⟩,⟨⟨(R u4 Z976 4),(R Z6100 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2189,(R Z7487 u64 64),Z2189,Z2189⟩,(R u124 (R u121 Z2973 121) 124),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4720,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1363,(R Z6530 u64 64),Z1363,Z1363⟩,Z2412,(R Z3314 u96 96)⟩,⟨⟨Z387,(R Z5143 u86 86),Z387,Z387⟩,⟨Z1659,Z6914,Z1659,Z1659⟩,Z2623,Z3645⟩,⟨⟨(R u78 Z685 78),(R Z5782 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7246,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u53 Z2818 53),Z3886⟩,⟨⟨(R u68 Z1013 68),Z6182,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2224,Z7634,Z2224,Z2224⟩,(R u121 Z3036 121),Z4306⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4945 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1399 32),Z6638,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2451 u79 79),Z3376⟩,⟨⟨(R Z462 u14 14),(R Z5178 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1776,(R Z6991 u64 64),Z1776,Z1776⟩,(R Z2692 u60 60),Z3726⟩,⟨⟨(R u78 Z799 78),Z5855,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z2024 u104 104),Z7415,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z2883 u64 64),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u87 Z1177 87),Z6286,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2243,Z7668,Z2243,Z2243⟩,(R u124 Z3096 124),Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4552,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1197 32),Z6306,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2273,(R Z7676 u104 104),Z2273,Z2273⟩,(R u124 Z3101 124)⟩,⟨⟨(R u1 Z176 1),(R (R Z4972 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u124 Z1429 124),(R Z6654 u104 104),(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2458,Z3385⟩,⟨⟨(R Z490 u106 106),(R Z5188 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1794,(R (R Z7026 u64 64) u104 104),Z1794,Z1794⟩,(R u124 Z2701 124),Z3735⟩,⟨⟨(R u65 Z843 65),Z5868,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2029,Z7426,Z2029,Z2029⟩,(R Z2910 u104 104),(R (R Z4102 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4608,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),Z6382,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,(R Z7781 u64 64),Z2342,Z2342⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z256 78),(R (R Z5029 u15 15) u79 79),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u30 Z1507 30),(R Z6710 u64 64),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2493,Z3445⟩,⟨⟨(R u4 Z563 4),Z5417,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1836 4),Z7080,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2741 117),Z3787⟩,⟨⟨(R Z915 u86 86),Z6042,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u121 Z2126 121),Z7466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2940 121),(R Z4145 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4680,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1335 u94 94),Z6474,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u78 Z2384 78),(R Z7838 u104 104),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3258⟩,⟨⟨(R u4 Z346 4),(R Z5077 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6825,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2576,Z3574⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5715 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u117 Z1909 117),Z7220,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2762 53),Z3873⟩,⟨⟨(R u4 Z986 4),Z6126,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2209,Z7571,Z2209,Z2209⟩,(R u121 Z2981 121),(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1375,(R Z6600 u64 64),Z1375,Z1375⟩,Z2428,Z3339⟩,⟨⟨(R u65 Z418 65),(R (R Z5155 u86 86) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),(R Z6945 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,Z3690⟩,⟨⟨(R u78 Z696 78),Z5806,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1977,Z7287,Z1977,Z1977⟩,(R u117 (R u87 Z2836 87) 117),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),(R Z6210 u104 104),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2232,(R Z7642 u64 64),Z2232,Z2232⟩,(R u121 Z3041 121),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4564 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1218 87),(R Z6326 u104 104),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u124 Z2285 124),Z7682,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3105⟩,⟨⟨(R u1 Z186 1),(R (R Z5004 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1441 u96 96),(R (R Z6670 u64 64) u104 104),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2465,Z3413⟩,⟨⟨(R Z540 u79 79),Z5339,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1813,(R Z7033 u64 64),Z1813,Z1813⟩,(R u124 Z2710 124),Z3754⟩,⟨⟨Z859,Z5970,Z859,Z859⟩,⟨Z2050,Z7432,Z2050,Z2050⟩,(R u57 Z2921 57),(R (R Z4113 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4634,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,Z6402,Z1288,Z1288⟩,⟨Z2347,(R Z7820 u104 104),Z2347,Z2347⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z5038 u15 15) u79 79),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6733,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R Z2502 u104 104),Z3471⟩,⟨⟨(R u68 Z577 68),Z5536,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1853 68),(R Z7117 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2747 117),Z3803⟩,⟨⟨(R Z942 u23 23),Z6074,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2147,(R Z7476 u104 104),Z2147,Z2147⟩,(R u121 Z2944 121),(R Z4156 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4692,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1339 u94 94),(R Z6490 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,(R Z7845 u64 64),Z2401,Z2401⟩,(R u124 Z3291 124)⟩,⟨⟨(R u4 Z353 4),(R Z5086 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1612 32),(R Z6855 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2601,Z3613⟩,⟨⟨(R u78 Z634 78),Z5736,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u117 Z1917 117),(R Z7232 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2784 117),Z3877⟩,⟨⟨(R u68 Z999 68),Z6150,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2216,(R Z7577 u64 64),Z2216,Z2216⟩,(R u57 Z3013 57),Z4256⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1387,Z6614,Z1387,Z1387⟩,Z2435,Z3353⟩,⟨⟨(R u65 Z427 65),(R Z5164 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1736,(R Z6970 u64 64),Z1736,Z1736⟩,Z2663,Z3707⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5837,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1995,Z7308,Z1995,Z1995⟩,(R u117 Z2846 117),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨(R u30 Z1093 30),Z6234,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2236,(R Z7659 u64 64),Z2236,Z2236⟩,(R u124 Z3088 124),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4573 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R Z6346 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,(R Z7687 u64 64),Z2299,Z2299⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1496 u94 94),Z6682,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2475 u64 64),Z3420⟩,⟨⟨Z546,(R Z5381 u106 106),Z546,Z546⟩,⟨Z1818,Z7038,Z1818,Z1818⟩,(R u53 Z2726 53),Z3759⟩,⟨⟨Z889,Z5998,Z889,Z889⟩,⟨(R Z2056 u38 38),(R Z7438 u104 104),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z2932 121),(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4668,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1302,(R Z6426 u104 104),Z1302,Z1302⟩,⟨Z2354,Z7825,Z2354,Z2354⟩,(R Z3233 u64 64)⟩,⟨⟨(R u87 Z323 87),(R (R Z5046 u15 15) u79 79),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u32 Z1557 32),Z6781,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R Z2506 u104 104),Z3491⟩,⟨⟨(R u68 Z587 68),Z5564,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1864 68),(R Z7169 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2751 117),Z3829⟩,⟨⟨Z967,Z6090,Z967,Z967⟩,⟨Z2156,(R Z7482 u64 64),Z2156,Z2156⟩,(R u57 Z2954 57),(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4708,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1349,Z6502,Z1349,Z1349⟩,Z2406,(R u124 Z3301 124)⟩,⟨⟨(R u68 Z371 68),(R Z5114 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6898,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2610,Z3637⟩,⟨⟨(R u78 Z680 78),Z5752,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u102 Z1969 102),(R Z7242 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u53 Z2808 53),Z3882⟩,⟨⟨(R u68 Z1008 68),(R Z6168 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2221,(R Z7620 u104 104),Z2221,Z2221⟩,(R u124 (R u121 Z3027 121) 124),Z4291⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1393,(R Z6628 u64 64),Z1393,Z1393⟩,Z2448,Z3372⟩,⟨⟨Z436,(R Z5171 u86 86),Z436,Z436⟩,⟨(R u102 Z1750 102),Z6979,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2673,Z3719⟩,⟨⟨(R u32 Z778 32),Z5849,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z2021,Z7399,Z2021,Z2021⟩,Z2878,(R (R Z4086 u15 15) u79 79)⟩,⟨⟨(R u87 Z1163 87),Z6266,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2240,Z7665,Z2240,Z2240⟩,(R u124 Z3093 124),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4586 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1270 121),Z6358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2321,(R Z7720 u104 104),Z2321,Z2321⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z249 u14 14),(R (R Z5021 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z6698 u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2486,Z3427⟩,⟨⟨(R u4 Z555 4),Z5406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1828 4),Z7071,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2737 117),Z3778⟩,⟨⟨Z905,Z6022,Z905,Z905⟩,⟨(R u57 Z2095 57),(R Z7443 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2936 121),(R Z4132 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4673,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1317,Z6450,Z1317,Z1317⟩,⟨(R u102 Z2376 102),(R Z7834 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3243⟩,⟨⟨(R u4 Z339 4),(R (R Z5052 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1592,(R Z6805 u64 64),Z1592,Z1592⟩,(R u121 (R u117 Z2544 117) 121),Z3500⟩,⟨⟨Z599,Z5586,Z599,Z599⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7194,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u53 Z2755 53),Z3854⟩,⟨⟨(R u4 Z978 4),Z6106,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2194,Z7508,Z2194,Z2194⟩,(R u124 (R u121 Z2974 121) 124),(R Z4173 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4731,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1366,(R Z6532 u64 64),Z1366,Z1366⟩,Z2413,Z3318⟩,⟨⟨(R u1 Z389 1),(R Z5146 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z6916 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,Z3647⟩,⟨⟨(R u78 Z687 78),(R Z5785 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7262,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u53 Z2820 53),(R Z3902 u86 86)⟩,⟨⟨(R u68 Z1015 68),Z6186,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2225,(R Z7637 u104 104),Z2225,Z2225⟩,(R u121 Z3037 121),Z4308⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4950 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1400 32),Z6642,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R Z2452 u79 79),Z3378⟩,⟨⟨Z464,(R Z5181 u86 86),Z464,Z464⟩,⟨Z1782,(R Z7015 u64 64),Z1782,Z1782⟩,Z2693,Z3727⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5856,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z2025 u104 104),(R Z7417 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2903,(R (R Z4094 u15 15) u79 79)⟩,⟨⟨(R u87 Z1178 87),(R Z6290 u64 64),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2264,Z7670,Z2264,Z2264⟩,(R u124 Z3097 124),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4553 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u32 Z1202 32),Z6314,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2274 124),(R (R Z7677 u64 64) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u1 Z180 1),(R (R Z4974 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u124 Z1430 124),(R Z6658 u104 104),(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2459,Z3386⟩,⟨⟨(R Z514 u15 15),(R Z5192 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1797,Z7028,Z1797,Z1797⟩,(R u124 Z2703 124),Z3737⟩,⟨⟨(R u65 Z845 65),Z5871,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2038,Z7427,Z2038,Z2038⟩,(R Z2911 u104 104),(R (R Z4104 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),Z6386,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2344,(R (R Z7786 u64 64) u104 104),Z2344,Z2344⟩,Z3205⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R (R Z5032 u15 15) u79 79),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u30 Z1509 30),Z6716,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2496,Z3446⟩,⟨⟨(R u4 Z564 4),Z5429,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1837 4),Z7107,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2742 117),Z3789⟩,⟨⟨Z917,Z6046,Z917,Z917⟩,⟨(R u121 Z2128 121),Z7471,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2941 121),(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4685,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1336 u94 94),Z6478,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R Z7839 u64 64) u104 104),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,Z3259⟩,⟨⟨(R u4 Z347 4),(R (R Z5078 u86 86) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6828 u64 64),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2581,Z3575⟩,⟨⟨(R u78 Z631 78),Z5723,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u117 Z1911 117),Z7224,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2780 117),Z3874⟩,⟨⟨(R u4 Z987 4),Z6138,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2210,(R Z7572 u104 104),Z2210,Z2210⟩,(R u57 Z3010 57),(R Z4185 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1377,Z6602,Z1377,Z1377⟩,Z2430,Z3341⟩,⟨⟨(R u65 Z421 65),(R (R Z5156 u86 86) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R Z6958 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,Z3691⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5816,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1982,(R Z7289 u64 64),Z1982,Z1982⟩,(R u117 Z2843 117),(R (R Z4062 u15 15) u79 79)⟩,⟨⟨(R u30 Z1087 30),Z6214,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2233,(R Z7654 u104 104),Z2233,Z2233⟩,(R u124 Z3084 124),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4565 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6330,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u124 Z2287 124),Z7683,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z5005 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1447,(R (R Z6672 u64 64) u104 104),Z1447,Z1447⟩,Z2467,Z3415⟩,⟨⟨(R Z541 u79 79),Z5365,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1814,Z7034,Z1814,Z1814⟩,Z2715,Z3756⟩,⟨⟨Z864,Z5974,Z864,Z864⟩,⟨(R Z2052 u38 38),(R Z7433 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z2929 57),(R (R Z4114 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1294 30),Z6406,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2348,(R Z7821 u104 104),Z2348,Z2348⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z303 u15 15),(R (R Z5040 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u30 Z1518 30),Z6736,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2503,Z3472⟩,⟨⟨(R u68 Z580 68),Z5540,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1854 68),(R Z7144 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2748 117),Z3823⟩,⟨⟨(R u87 Z950 87),(R Z6078 u104 104),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2149,(R Z7477 u104 104),Z2149,Z2149⟩,(R u121 Z2945 121),(R Z4157 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4696,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1340 u94 94),(R Z6491 u64 64),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2402,(R Z7847 u64 64),Z2402,Z2402⟩,(R u124 Z3295 124)⟩,⟨⟨(R u68 Z361 68),(R Z5087 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1614 32),(R (R Z6873 u64 64) u104 104),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2602,Z3619⟩,⟨⟨(R u78 Z635 78),Z5741,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u102 Z1957 102),Z7234,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u117 (R u102 Z2785 102) 117),Z3878⟩,⟨⟨(R u68 Z1002 68),Z6154,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2217,Z7586,Z2217,Z2217⟩,(R u57 Z3014 57),Z4272⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1389,Z6618,Z1389,Z1389⟩,Z2438,Z3355⟩,⟨⟨(R u65 Z428 65),(R Z5165 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1738 u38 38),Z6975,(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2665,Z3710⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5842,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z2003,Z7340,Z2003,Z2003⟩,(R u117 (R u87 Z2847 87) 117),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u87 Z1158 87),Z6238,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2237,(R Z7661 u104 104),Z2237,Z2237⟩,(R u124 Z3090 124),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4576 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1250 57),(R Z6348 u64 64),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2316,(R Z7699 u104 104),Z2316,Z2316⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1497 u94 94),(R Z6686 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2481,Z3422⟩,⟨⟨(R u4 Z548 4),Z5388,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1822 4),Z7042,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2728 53),Z3763⟩,⟨⟨Z890,Z6002,Z890,Z890⟩,⟨Z2083,Z7439,Z2083,Z2083⟩,(R u121 Z2933 121),(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4669,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 Z1305 30),Z6430,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2360,Z7827,Z2360,Z2360⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z329 u79 79),(R (R Z5047 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1560 32),Z6782,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3493⟩,⟨⟨(R u68 Z589 68),Z5570,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1865 u104 104),(R Z7171 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u117 Z2752 117),Z3830⟩,⟨⟨Z970,Z6094,Z970,Z970⟩,⟨Z2157,Z7484,Z2157,Z2157⟩,(R u57 Z2955 57),(R Z4164 u86 86)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4714,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1355,(R Z6510 u104 104),Z1355,Z1355⟩,Z2407,(R u124 Z3302 124)⟩,⟨⟨(R u68 Z372 68),(R Z5140 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1623 32),(R Z6900 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2611,Z3641⟩,⟨⟨(R u78 Z682 78),(R Z5772 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u102 Z1970 102),Z7243,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u53 Z2809 53),Z3883⟩,⟨⟨(R u68 Z1010 68),Z6174,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2222,Z7627,Z2222,Z2222⟩,(R u124 (R u121 Z3028 121) 124),Z4292⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1394,(R Z6630 u104 104),Z1394,Z1394⟩,(R Z2449 u79 79),Z3373⟩,⟨⟨Z440,(R Z5176 u86 86),Z440,Z440⟩,⟨(R Z1762 u106 106),(R Z6981 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2679,Z3721⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5852,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z2022,(R Z7405 u104 104),Z2022,Z2022⟩,(R Z2880 u64 64),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u87 Z1169 87),(R Z6270 u104 104),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2241,(R Z7666 u64 64),Z2241,Z2241⟩,(R u124 Z3094 124),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4588 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1271 121),Z6370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2325,Z7727,Z2325,Z2325⟩,Z3158⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5022 u15 15) u79 79),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z6700 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2487,Z3430⟩,⟨⟨(R u4 Z557 4),Z5407,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1831 4),(R Z7076 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2738 117),Z3780⟩,⟨⟨(R Z911 u86 86),(R Z6026 u64 64),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u121 Z2121 121),(R Z7455 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2937 121),(R Z4133 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4675,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1322,Z6462,Z1322,Z1322⟩,⟨(R u78 Z2378 78),(R Z7835 u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3244⟩,⟨⟨(R u4 Z340 4),(R (R Z5053 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1594 87),Z6806,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 (R u117 Z2550 117) 121),Z3505⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5708 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7197,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u53 Z2757 53),Z3861⟩,⟨⟨(R u4 Z980 4),Z6110,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2196,(R Z7511 u64 64),Z2196,Z2196⟩,(R u124 (R u121 Z2976 121) 124),(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4732,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1370,Z6570,Z1370,Z1370⟩,Z2415,Z3319⟩,⟨⟨(R u1 Z392 1),(R (R Z5149 u86 86) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R Z6931 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3651⟩,⟨⟨(R u78 Z689 78),(R Z5788 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7264 u64 64),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u117 Z2833 117),Z3910⟩,⟨⟨(R u68 Z1016 68),Z6190,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2226,Z7639,Z2226,Z2226⟩,(R u121 Z3038 121),Z4310⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4959 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1418 u60 60),Z6646,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R Z2453 u79 79),Z3380⟩,⟨⟨(R Z466 u14 14),(R Z5182 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1787,Z7018,Z1787,Z1787⟩,(R u124 Z2694 124),Z3729⟩,⟨⟨Z811,Z5858,Z811,Z811⟩,⟨(R Z2026 u104 104),Z7419,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R Z2906 u104 104),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u87 Z1179 87),Z6294,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2266 u60 60),(R Z7672 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3098 124),Z4529⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19630 ok19630)
