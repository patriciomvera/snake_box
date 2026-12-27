import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30302 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457359) (lf 720654008926339086) (lf 155655)) (node (lf 122606218043535) (lf 116557293060180) (lf 8191237177614407335996) (lf 122606218043535)) (node (lf 1630279) (lf 117654455762990) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1144040763551432790) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3383707) (lf 8191048005539336503318) (lf 1812062219)) (node (lf 1400875) (lf 7896017198347805163550) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 9298140896832749518900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 1022418280415428628) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 117656804573230) (lf 6125057710773940551712) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 94564711252012) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1135012667535654970) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 137999849750566) (lf 2072701) (lf 2072701))) (node (node (lf 10805797005) (lf 9060515898) (lf 7969849213937586257956) (lf 10805797005)) (node (lf 1135012671898681516) (lf 981879283478380588) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 139103053766869) (lf 1144034165005172800) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244321) (lf 1044959921273897028) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3440987) (lf 8117315068041846112270) (lf 1335435)) (node (lf 106113677910161) (lf 119855827943514) (lf 8191327250706466537534) (lf 106113677910161)) (node (lf 5973286983) (lf 954862082686631988) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 1022399588180606988) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11610988683) (lf 86868129726469) (lf 8117315072439892623382) (lf 11610988683)) (node (lf 103915460059277) (lf 954849988058759198) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 138546787074102) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1022424877619511318) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 864790088797028357) (lf 882793492458635296) (lf 47832447049751)) (node (lf 31339772698647) (lf 864785690750533676) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 139651801792570) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024065) (lf 124806918242352) (lf 1024065) (lf 1024065))) (node (node (lf 14832279693) (lf 954868679756480517) (lf 7231979452087373643814) (lf 14832279693)) (node (lf 139650863194270) (lf 981883680853491758) (lf 139650863194270) (lf 139650863194270)) (node (lf 122610245099727) (lf 1135023662652096588) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408175) (lf 6936615359831718608908) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3539301) (lf 8117504219226196017166) (lf 188423)) (node (lf 99517413499043) (lf 139653412855910) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 139650056798260) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1022398488803180558) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 864785695381127212) (lf 7969876227838769135638) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 981871586225782814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 138546787221558) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 137999447097376) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 139650056749061) (lf 8117423164328507850784) (lf 2214797333)) (node (lf 12416622761) (lf 864785691555921964) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 126450683117626) (lf 14564368585) (lf 14564368585)) (node (lf 3195149) (lf 138003608223792) (lf 3195149) (lf 3195149))) (node (node (lf 52229017165847) (lf 1135012668274344000) (lf 999902477677985840) (lf 52229017165847)) (node (lf 4362575905) (lf 117653516009518) (lf 4362575905) (lf 4362575905)) (node (lf 6376104017) (lf 139654889177164) (lf 6376104017) (lf 6376104017)) (node (lf 3473719) (lf 7231952416195958210572) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646727) (lf 3391859) (lf 990873288056373268) (lf 1646727)) (node (lf 2751782949) (lf 86865311285278) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688525) (lf 7822347327737772490804) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501029) (lf 1022424877082640398) (lf 8389501029) (lf 8389501029))) (node (node (lf 936836693155233932) (lf 1135001673023848492) (lf 8117288053041151606810) (lf 936836693155233932)) (node (lf 98968060313746) (lf 963857188387471390) (lf 98968060313746) (lf 98968060313746)) (node (lf 121510599237843) (lf 119853479051318) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443580633) (lf 1130525562998865952) (lf 16443580633) (lf 16443580633))) (node (node (lf 7969822190145161576596) (lf 138547391594550) (lf 6789149506826970382372) (lf 7969822190145161576596)) (node (lf 68723570860085) (lf 139649520074796) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 8486430120989594075200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 1022435875286089788) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614550765582) (lf 17046274053) (lf 7674692312553558081592) (lf 86441664369572614550765582)) (node (lf 13624713411) (lf 117653516156974) (lf 13624713411) (lf 13624713411)) (node (lf 5973352481) (lf 1144031967324061780) (lf 5973352481) (lf 5973352481)) (node (lf 3359043) (lf 7010438366023221690382) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 7231844330904412749838) (lf 286739)) (node (lf 8191075032088930599054) (lf 1135023663390621780) (lf 7969930291925018607676) (lf 8191075032088930599054)) (node (lf 98530627489893313900199942) (lf 1135026961187029038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127207) (lf 139652607279194) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624254603) (lf 774706006386376734) (lf 6936696430122569564182) (lf 13624254603)) (node (lf 3959775267) (lf 1144013272002232350) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300615) (lf 139650057142324) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906709713) (lf 1130511268542185492) (lf 15906709713) (lf 15906709713))) (node (node (lf 10182836929063844724740) (lf 9060515886) (lf 7969732118148251156512) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 810742494550982700) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 117653516156986) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389500989) (lf 1130506871703568422) (lf 8389500989) (lf 8389500989))) (node (node (lf 12684845205) (lf 138547391594554) (lf 8191345250811324891172) (lf 12684845205)) (node (lf 35738356244511) (lf 1035922479141126188) (lf 35738356244511) (lf 35738356244511)) (node (lf 138553297944788) (lf 9298194946625347829824) (lf 138553297944788) (lf 138553297944788)) (node (lf 3424547) (lf 1130525565549002822) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1597603) (lf 3318163) (lf 999877188910448654) (lf 1597603)) (node (lf 2617548835) (lf 1135026961925505114) (lf 8191291225207982391364) (lf 2617548835)) (node (lf 7047028805) (lf 1035926877187260468) (lf 7047028805) (lf 7047028805)) (node (lf 1908937) (lf 1130494775330652172) (lf 1908937) (lf 1908937))) (node (node (lf 25840603766799) (lf 1134993976576671774) (lf 7969822184643240591382) (lf 25840603766799)) (node (lf 1062944631225090188) (lf 1035914782559387678) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448521) (lf 963875879145439286) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395718072385586) (lf 1130525562327777302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171548823) (lf 98964972601396) (lf 6936804522011184791584) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 1135001672419295276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176198) (lf 1035944469373550650) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260675) (lf 124807320944688) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 963875882299736128) (lf 8117504232420335550502) (lf 990879889287708812)) (node (lf 4362592317) (lf 3892756526) (lf 4362592317) (lf 4362592317)) (node (lf 122610245034143) (lf 1035945568885194828) (lf 122610245034143) (lf 122610245034143)) (node (lf 3522863) (lf 6051252709085342334988) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3457383) (lf 8560280120191559106574) (lf 1237127)) (node (lf 810742502000967812) (lf 139654889267324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107537483) (lf 7896071253637961613364) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 1022401787338113038) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 927836090164428844) (lf 7969930271034297679894) (lf 2214731789)) (node (lf 35737416605737) (lf 139648580550686) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 113256409186358) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 1130506871300915232) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972959257) (lf 9060171830) (lf 8117450185926272122912) (lf 5972959257)) (node (lf 864792845361676440) (lf 8043645201829859950636) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 52233044189267) (lf 139653412601914) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326221) (lf 1130507972423172152) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 139650862735424) (lf 999903577189630000) (lf 17044242358287)) (node (lf 4362477601) (lf 138546787074094) (lf 4362477601) (lf 4362477601)) (node (lf 778329) (lf 9298122896727891165262) (lf 778329) (lf 778329)) (node (lf 3227961) (lf 8191201122429109239820) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646725) (lf 3539315) (lf 8560262109091584475156) (lf 1646725)) (node (lf 3288670245) (lf 963857187447619614) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 1144027567130001460) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 1022431474152505358) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 98964972404782) (lf 7010609509406131847194) (lf 5570207763)) (node (lf 31339638464533) (lf 1144034162723471390) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 138546787418166) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376463576) (lf 124805575999524) (lf 16376463576) (lf 16376463576))) (node (node (lf 50031738707979) (lf 17046757430) (lf 7674593222366639472676) (lf 50031738707979)) (node (lf 68723839311917) (lf 9298086849239174463532) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956382669815962) (lf 8043735284817523802176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 1022424880303865918) (lf 3277079) (lf 3277079))) (node (node (lf 88521357582479) (lf 954876379760590926) (lf 8117450199120411656248) (lf 88521357582479)) (node (lf 1613893) (lf 138546787221550) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1144034166347350100) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 7969669057857863204878) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 8191075022739054264334) (lf 1204357)) (node (lf 1318945) (lf 139652204912724) (lf 8191327249606954909756) (lf 1318945)) (node (lf 7896134315035445444742) (lf 17046470702) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 1135033558256894052) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 86870478733342) (lf 7674566193072293806102) (lf 11476885643)) (node (lf 94569476931722) (lf 954849988058726430) (lf 94569476931722) (lf 94569476931722)) (node (lf 122609573945487) (lf 105557411708982) (lf 122609573945487) (lf 122609573945487)) (node (lf 15973843152) (lf 1022405086409916438) (lf 15973843152) (lf 15973843152))) (node (node (lf 10182981059645284720644) (lf 138547525812270) (lf 6936723457217891975200) (lf 10182981059645284720644)) (node (lf 9002857885867424759956) (lf 7600869300864496861228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 138546787221562) (lf 52232641372183) (lf 52232641372183)) (node (lf 1139548161054703804) (lf 1022425978204897318) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14832607387) (lf 17046126599) (lf 990883183661023270) (lf 14832607387)) (node (lf 34638576148527) (lf 1144040760732860460) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087583) (lf 963883575726948428) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 1022438076188426328) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3473761) (lf 7969840194643703595022) (lf 172037)) (node (lf 11476983971) (lf 126452897726564) (lf 8117540278809540624454) (lf 11476983971)) (node (lf 13490512069) (lf 98961147248692) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1130511268005314572) (lf 893003) (lf 893003))) (node (node (lf 113810124972175) (lf 94566925844524) (lf 7674692293861860409366) (lf 113810124972175)) (node (lf 26941189349391) (lf 7822284265248361283614) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 1135012667535654966) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1022424877887946778) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 981883683873701940) (lf 7010609512704666730528) (lf 963853893275631750)) (node (lf 35737953558581) (lf 927836086473277484) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 117654455763002) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 124807857881136) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853150860) (lf 981890280943468608) (lf 8560280133385698639910) (lf 990895282853150860)) (node (lf 35738356162593) (lf 119852807667758) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579551) (lf 1035947767908483148) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260721) (lf 8191075021639542636556) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3359083) (lf 6125039689778361270292) (lf 598033)) (node (lf 88858040197222780681601030) (lf 7084324430306089467934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 1144019870548492340) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 1130494775464869902) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 963864887183458348) (lf 8191327228716233981974) (lf 5436088337)) (node (lf 11215908654132547092496) (lf 8486430102297896402974) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 46734814781461) (lf 981901273039798326) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 1130511269347491872) (lf 2007253) (lf 2007253))) (node (node (lf 12416393367) (lf 9060319286) (lf 8117504229121800667168) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1144019870011621420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 963875879145537600) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 1130525564609478712) (lf 3260687) (lf 3260687))) (node (node (lf 52228882915343) (lf 117656804573260) (lf 1044942872669356080) (lf 52228882915343)) (node (lf 106115557171361) (lf 963875879145439278) (lf 106115557171361) (lf 106115557171361)) (node (lf 778273) (lf 1144034165944696910) (lf 778273) (lf 778273)) (node (lf 3391803) (lf 8191291194421656813580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3219847) (lf 6125012669280108625942) (lf 1384601)) (node (lf 7046832169) (lf 1134993975837835294) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 9298113875234985246772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 1022438071222370318) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 8925954094) (lf 7969849208440028119066) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 1144040759793336350) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 139654889177142) (lf 121510330671253) (lf 121510330671253)) (node (lf 15571026104) (lf 1022421580024102948) (lf 15571026104) (lf 15571026104))) (node (node (lf 10671579275) (lf 9060319290) (lf 999889283538354212) (lf 10671579275)) (node (lf 12953559221) (lf 954857685714108460) (lf 12953559221) (lf 12953559221)) (node (lf 8389369947) (lf 8043744292016778559552) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 1022439173955239998) (lf 3277083) (lf 3277083))) (node (node (lf 122606352326799) (lf 113258758176846) (lf 8560280143281303289912) (lf 122606352326799)) (node (lf 55531042054213) (lf 1135020364117164078) (lf 55531042054213) (lf 55531042054213)) (node (lf 811043) (lf 1144040763417215060) (lf 811043) (lf 811043)) (node (lf 3375437) (lf 7010456380421731205134) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 7010510423617259749390) (lf 1204359)) (node (lf 10805829785) (lf 1135024762902249558) (lf 8191246185913173721150) (lf 10805829785)) (node (lf 8486466157489704943750) (lf 98959939256372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999206) (lf 124805576613924) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 42334217707533) (lf 927828393717252126) (lf 6936714444521079078934) (lf 42334217707533)) (node (lf 33538393350157) (lf 139648580370462) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 117653516009526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 137998776008726) (lf 958563) (lf 958563))) (node (node (lf 14295441557) (lf 98964972421172) (lf 8191102054232423186464) (lf 14295441557)) (node (lf 31339772796951) (lf 810742497637990444) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110882003) (lf 981897974504865850) (lf 122610110882003) (lf 122610110882003)) (node (lf 140204511707358) (lf 1022438072832983078) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 12684894349) (lf 105562176585792) (lf 7010609516003201613862) (lf 12684894349)) (node (lf 140200686117023) (lf 864790088797028398) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909938767) (lf 963886874261880908) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375405) (lf 1130525567025397852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3391845) (lf 8191210130727875624974) (lf 1220741)) (node (lf 55528894275619) (lf 17046741092) (lf 8191345275000580702288) (lf 55528894275619)) (node (lf 14027399365) (lf 981883680853540916) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1130522263121756172) (lf 811083) (lf 811083))) (node (node (lf 927820697673220230) (lf 810742499986800684) (lf 7674701301061115166742) (lf 927820697673220230)) (node (lf 61027123601455) (lf 1144019869072097310) (lf 61027123601455) (lf 61027123601455)) (node (lf 6107586579) (lf 117653516156982) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1022408385615937568) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 1035926879268028468) (lf 8191201133424225517600) (lf 1677910037)) (node (lf 11511056563710617518104) (lf 94564711350316) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12691760790363645214744) (lf 119853479051322) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227913) (lf 138003205521456) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121435) (lf 1035933476337795136) (lf 1044936275599491120) (lf 34636831121435)) (node (lf 35738222010401) (lf 105557411708974) (lf 35738222010401) (lf 35738222010401)) (node (lf 1144036915530088606) (lf 138546787418188) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3473717) (lf 882782497342357516) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1106053) (lf 3539307) (lf 7969714097152671875092) (lf 1106053)) (node (lf 1035920284480454790) (lf 774706004037566494) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 981883680853688372) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 1022420479036063758) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 94567060504620) (lf 7010483408616565243930) (lf 14026940559)) (node (lf 3959873587) (lf 954849989132714014) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 981902372551442486) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 1130522264463933472) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563877013) (lf 8926298166) (lf 8560262115688654241824) (lf 14563877013)) (node (lf 35738222026805) (lf 981879282807177260) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584816600607743361050) (lf 139650862252096) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 1130511271226540092) (lf 3195157) (lf 3195157))) (node (node (lf 52231030431767) (lf 9060515916) (lf 990910671452045360) (lf 52231030431767)) (node (lf 106115490054304) (lf 1135012667535654958) (lf 106115490054304) (lf 106115490054304)) (node (lf 761937) (lf 1144052857642647630) (lf 761937) (lf 761937)) (node (lf 3522875) (lf 5682272792713718054926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3441021) (lf 7305604289999667413014) (lf 1138699)) (node (lf 15637749927) (lf 7084360459103108497438) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784583) (lf 9298122882434240004148) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 1130491477332590612) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 8926101550) (lf 7969930273233320935450) (lf 12013723795)) (node (lf 101716973740181) (lf 927836086473179180) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 963875879145439290) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 1022431475628900388) (lf 1007675) (lf 1007675))) (node (node (lf 120407194820755) (lf 117656804573242) (lf 7010609514903689986084) (lf 120407194820755)) (node (lf 12685058221) (lf 8043744281021662281772) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1144031965981884480) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 1130522266879852612) (lf 3490079) (lf 3490079))) (node (node (lf 105014032031887) (lf 139651802259534) (lf 7969849227131725791292) (lf 105014032031887)) (node (lf 109964384813188) (lf 116554944118830) (lf 109964384813188) (lf 109964384813188)) (node (lf 59930430971941) (lf 1144034166481567830) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490125) (lf 7969687072256372719630) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 6789122473134578204686) (lf 155659)) (node (lf 122608365592727) (lf 1035944471454072916) (lf 8560172059089269456956) (lf 122608365592727)) (node (lf 47834058006599) (lf 1135024762163740718) (lf 47834058006599) (lf 47834058006599)) (node (lf 65428391796839) (lf 1144052858179518550) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 9597722763) (lf 3309953) (lf 6125039690877872898070) (lf 9597722763)) (node (lf 3154485291) (lf 8043591150937750011934) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 1144034164199866420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1022420479438716948) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 119855693643822) (lf 6936714450018637217824) (lf 1220629)) (node (lf 101716973625493) (lf 1035922479140683820) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721043) (lf 139650862153786) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566573) (lf 1022418281623388198) (lf 8389566573) (lf 8389566573))) (node (node (lf 12684894363) (lf 126452763508794) (lf 7969876235535350530084) (lf 12684894363)) (node (lf 1564735) (lf 8486484153190006341676) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1035933474257403968) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 1022435875957178438) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3473755) (lf 846754799298150414) (lf 1597579)) (node (lf 12953329817) (lf 1035947769988956250) (lf 8191345265104976052286) (lf 12953329817)) (node (lf 7047028807) (lf 963869282075590708) (lf 7047028807) (lf 7047028807)) (node (lf 1621353596925313064) (lf 1022401787203895308) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 11611021453) (lf 86870344892446) (lf 990874387568001046) (lf 11611021453)) (node (lf 103915460010125) (lf 963857187447717918) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 17046126646) (lf 5436465229) (lf 5436465229)) (node (lf 811091) (lf 1022435872735952918) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 864790093427638324) (lf 972865486348222496) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 94563100704812) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 963886874261880890) (lf 119311441649815) (lf 119311441649815)) (node (lf 25770819648) (lf 138001057775664) (lf 25770819648) (lf 25770819648))) (node (node (lf 14832607381) (lf 954868683044978752) (lf 8117423167627042734118) (lf 14832607381)) (node (lf 139650863194270) (lf 98962757812270) (lf 139650863194270) (lf 139650863194270)) (node (lf 140202699612375) (lf 139652204494924) (lf 140202699612375) (lf 140202699612375)) (node (lf 3440943) (lf 7969633027961332547596) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3359079) (lf 8117540248023215046670) (lf 319495)) (node (lf 6641602578041397330052) (lf 139653412872294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 864790089602433076) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1130484879860072462) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 864785695515344940) (lf 8117450180428713984022) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 86868130103326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 17046274102) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 1022418281220735008) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 139650057412660) (lf 8191210140623480274976) (lf 3825410069)) (node (lf 12416622745) (lf 7600923344060025405484) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 138546787418170) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 1022420481854636088) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121423) (lf 139650862153733) (lf 882809985133166640) (lf 34636831121423)) (node (lf 35737953509409) (lf 119852807700526) (lf 35737953509409) (lf 35737953509409)) (node (lf 778333) (lf 8043735292514105196622) (lf 778333) (lf 778333)) (node (lf 3506487) (lf 7674674273965792755724) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1187973) (lf 3424627) (lf 7010609506107596963860) (lf 1187973)) (node (lf 3288670247) (lf 86866519244830) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 8043708256622689763380) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 1130511268139532302) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 1135001673158066220) (lf 8191075029336124031002) (lf 1204243)) (node (lf 1482805) (lf 9298122870339612098590) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1135026961187029046) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443580601) (lf 1044959918857977888) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269787) (lf 138547525812278) (lf 6936723459416915230756) (lf 1269787)) (node (lf 68723570860077) (lf 7896134299634698403884) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 9298086860234290741312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 1130522266342981692) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572064459407374) (lf 17046741068) (lf 8117423177522647384120) (lf 86441664369572064459407374)) (node (lf 14161584323) (lf 119852807847982) (lf 14161584323) (lf 14161584323)) (node (lf 729121) (lf 981901273710936148) (lf 729121) (lf 729121)) (node (lf 3195205) (lf 7231799294908138962958) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7674566188674247294990) (lf 548883)) (node (lf 8191210140627843104918) (lf 139652204494853) (lf 8117504244514963456060) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 139652607197230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 9298194960918998990938) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 86870478667806) (lf 7010483406417541988374) (lf 10403045515)) (node (lf 3959775243) (lf 86865311350814) (lf 3959775243) (lf 3959775243)) (node (lf 122609573945547) (lf 9298194940028278063156) (lf 122609573945547) (lf 122609573945547)) (node (lf 130857723298000) (lf 1022435872601735188) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981044251920580612) (lf 126452763508782) (lf 8117306070738196004896) (lf 10182981044251920580612)) (node (lf 134702322458773) (lf 810742494819418156) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 119852807847994) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389369917) (lf 1022421580158320678) (lf 8389369917) (lf 8389369917))) (node (node (lf 14832328853) (lf 138547525812282) (lf 828753594659766310) (lf 14832328853)) (node (lf 35738356211759) (lf 1135001672419672108) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1144040762075037760) (lf 1826911) (lf 1826911)) (node (lf 3457315) (lf 1022435876628267088) (lf 3457315) (lf 3457315)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7969822180245194080270) (lf 7158066364012550996100)) (node (lf 87650737709102135901454371) (lf 139652607549530) (lf 8560262135479863541828) (lf 87650737709102135901454371)) (node (lf 5973352521) (lf 1135006070465806388) (lf 5973352521) (lf 5973352521)) (node (lf 1908905) (lf 124803965386764) (lf 1908905) (lf 1908905))) (node (node (lf 43433863667727) (lf 139648580173829) (lf 8117396137233185439766) (lf 43433863667727)) (node (lf 1062952877763674252) (lf 1134993975837933598) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448465) (lf 981890277923356726) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 1022405086678351898) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 927840488210939956) (lf 7969822190140798730272) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 139649519894572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917878962176150) (lf 1135023662652096570) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3416479) (lf 138001460478000) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853200020) (lf 963875882433953856) (lf 8191291208715307974694) (lf 990895282853200020)) (node (lf 35738356228145) (lf 105557411676206) (lf 35738356228145) (lf 35738356228145)) (node (lf 140202699612319) (lf 1135024762163740748) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 720652909414711308) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3506535) (lf 5903633724897170210836) (lf 1368199)) (node (lf 810742502202318980) (lf 774706000413687838) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5167996939) (lf 8043645206227906461748) (lf 5167996939) (lf 5167996939)) (node (lf 1958115) (lf 1022405085873045518) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 927836090298646572) (lf 8117504223624242528278) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 7822347315643144585246) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1035941170838618166) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 1022421579755667488) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 105562042269750) (lf 7969885240535582031904) (lf 5973155865)) (node (lf 34638710399003) (lf 864785693166534700) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189211) (lf 139654889177146) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162383) (lf 1022424879901212728) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870935) (lf 113258757996620) (lf 891820483057057840) (lf 34636696870935)) (node (lf 106115691421881) (lf 17046126638) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376071201) (lf 1144031966921408590) (lf 6376071201) (lf 6376071201)) (node (lf 3277113) (lf 7969849200743446724620) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3252619) (lf 8191345242015231868948) (lf 1253521)) (node (lf 3825541157) (lf 981871586225537054) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 7896161325630509187124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 1022435872199081998) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 98965106622510) (lf 8117414153830718210074) (lf 1812127763)) (node (lf 33538661720085) (lf 1035914782559731742) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510599237781) (lf 17046470710) (lf 121510599237781) (lf 121510599237781)) (node (lf 16376463544) (lf 1022418281489170468) (lf 16376463544) (lf 16376463544))) (node (node (lf 10404224882845061103626) (lf 105562042269754) (lf 8191102056431446442020) (lf 10404224882845061103626)) (node (lf 68723570810925) (lf 1144027566593130540) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 954868680830386240) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 1022435875420307518) (lf 3293463) (lf 3293463))) (node (node (lf 105014166282391) (lf 963883579015348302) (lf 8117504242315940200504) (lf 105014166282391)) (node (lf 55530505150531) (lf 17046274094) (lf 55530505150531) (lf 55530505150531)) (node (lf 827491) (lf 1035944469373681748) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 8117243010447808053262) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 738668407435853838) (lf 1335429)) (node (lf 2214846489) (lf 981902375571374166) (lf 8191345264005464424508) (lf 2214846489)) (node (lf 8486430125394151096454) (lf 1135033558256893998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 139653412601956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 86870478766110) (lf 7969714098252183502870) (lf 13624369291)) (node (lf 1417261) (lf 981871586225602590) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 5100748854) (lf 122609439662223) (lf 122609439662223)) (node (lf 15973810384) (lf 1022408384944848918) (lf 15973810384) (lf 15973810384))) (node (node (lf 12147925139) (lf 17046741038) (lf 7674593220167616217120) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 17046274106) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1139548161054572732) (lf 1022435873809694758) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805747853) (lf 17046757434) (lf 1044926379994775590) (lf 10805747853)) (node (lf 34638576148511) (lf 1144052855360946220) (lf 34638576148511) (lf 34638576148511)) (node (lf 6376054863) (lf 1035941170838618188) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 1130524467245318232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3490145) (lf 8117414147233648443406) (lf 303109)) (node (lf 12013854883) (lf 138546787418117) (lf 8191345269503022563398) (lf 12013854883)) (node (lf 14027399367) (lf 927840484519788596) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022425976460066828) (lf 892971) (lf 892971))) (node (node (lf 113810124955787) (lf 94567060062252) (lf 7969840199041750106134) (lf 113810124955787)) (node (lf 34637904994343) (lf 7896071241543333707806) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107603027) (lf 139650862153782) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 1022438072027676698) (lf 2056419) (lf 2056419))) (node (node (lf 963857191877664902) (lf 98962757812229) (lf 7674692299359418548256) (lf 963857191877664902)) (node (lf 31339772813353) (lf 954857684640153644) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1035945568885194810) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 138001997414448) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 105559827677189) (lf 846777889042399280) (lf 1302559)) (node (lf 4362592305) (lf 126450682740782) (lf 4362592305) (lf 4362592305)) (node (lf 140202699514015) (lf 1135026961187029068) (lf 140202699514015) (lf 140202699514015)) (node (lf 3309873) (lf 6936714439023520940044) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3391851) (lf 6789122476433113088020) (lf 598041)) (node (lf 88859811120685952419553286) (lf 774706002426953758) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698537163) (lf 927840484519936052) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 124804099604494) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 981879285692973100) (lf 8191345243114743496726) (lf 5436219409)) (node (lf 1466419) (lf 9298086841542593069086) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 116554944118838) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007221) (lf 1022425977802244128) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 116557158711350) (lf 8191291205416773091360) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 927836086473424940) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 981890277923455040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 1044959920468590648) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431771) (lf 119855693643852) (lf 990900775847247920) (lf 52231030431771)) (node (lf 106115624304824) (lf 981890277923356718) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241853521) (lf 1035941170838798414) (lf 6241853521) (lf 6241853521)) (node (lf 3440955) (lf 8191327223218675843084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646745) (lf 3375485) (lf 6936669408524805292054) (lf 1646745)) (node (lf 7046897705) (lf 139648580304926) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114897932) (lf 1144030865664933940) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1130524462279262222) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 9060171822) (lf 8117423161029972967450) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1144052854421422110) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206549) (lf 105558217064506) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 1130507971080994852) (lf 2056315) (lf 2056315))) (node (node (lf 14698143899) (lf 113258757996602) (lf 6936804524210208047140) (lf 14698143899)) (node (lf 139101174472885) (lf 8486457131592242069548) (lf 139101174472885) (lf 139101174472885)) (node (lf 51133398294605) (lf 963875880085143616) (lf 51133398294605) (lf 51133398294605)) (node (lf 3408159) (lf 1022425980218163268) (lf 3408159) (lf 3408159))) (node (node (lf 122608365609119) (lf 1035941173053407310) (lf 7231979464182001549372) (lf 122608365609119)) (node (lf 55531042086981) (lf 139651801792558) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1144052858045300820) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 7231817309306648477710) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 7305658328797149446158) (lf 1335431)) (node (lf 10805829777) (lf 139652339114070) (lf 7969930293024530235454) (lf 10805829777)) (node (lf 1646665) (lf 864790088797044788) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 1022395190134030348) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887652990688889487364) (lf 954849991481524254) (lf 8117306065240637866006) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 864777994169171998) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 119852807700534) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958547) (lf 1022420479572934678) (lf 958547) (lf 958547))) (node (node (lf 14295670933) (lf 98965106638900) (lf 828750296124882976) (lf 14295670933)) (node (lf 34638441930791) (lf 9297969755648862617644) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 113256409186362) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204511707326) (lf 1130524463889874982) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14832377997) (lf 927847081589604357) (lf 7231970444888118886438) (lf 14832377997)) (node (lf 12886466718) (lf 98961147199534) (lf 12886466718) (lf 12886466718)) (node (lf 52232909938719) (lf 981901273039798348) (lf 52232909938719) (lf 52232909938719)) (node (lf 3440941) (lf 5903597691702104670220) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3424613) (lf 7969876223440722624526) (lf 1351813)) (node (lf 55528894308389) (lf 17046757476) (lf 8191345279398627213400) (lf 55528894308389)) (node (lf 14564270277) (lf 98962757861428) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1022438071088152588) (lf 811051) (lf 811051))) (node (node (lf 927828394321764486) (lf 94566925910060) (lf 7969849206241004863510) (lf 927828394321764486)) (node (lf 34637770711055) (lf 927828389892030494) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 119852807847990) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 747685507328426016) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1135006070465789957) (lf 7231979448788838760480) (lf 2214797335)) (node (lf 11511056563710483300376) (lf 1035922479140782124) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14564384981) (lf 1035947767908483130) (lf 14564384981) (lf 14564384981)) (node (lf 3260681) (lf 124809334456368) (lf 3260681) (lf 3260681))) (node (node (lf 52229017165851) (lf 1035933476472012864) (lf 855787287454646320) (lf 52229017165851)) (node (lf 4362575929) (lf 5100748846) (lf 4362575929) (lf 4362575929)) (node (lf 1144036915530023070) (lf 17046470732) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 936825693676109836) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187975) (lf 3285391) (lf 8117288049742616723476) (lf 1187975)) (node (lf 126455112851590) (lf 9297933719155262193694) (lf 126455112851590) (lf 126455112851590)) (node (lf 981897982089117834) (lf 98962758008884) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1663147) (lf 1130506870092955662) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 1035922481221517356) (lf 7231844337501482516506) (lf 10805715085)) (node (lf 3959840787) (lf 8486457123895660675102) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 117654455762998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 1022438072430329888) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 9060515894) (lf 8191345248612301635616) (lf 12416458905)) (node (lf 35738222026797) (lf 94564711497772) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825607806998102042) (lf 7896134310629814681664) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227925) (lf 1022425979681292348) (lf 3227925) (lf 3227925))) (node (node (lf 52231030431759) (lf 126452897726540) (lf 999920069864292400) (lf 52231030431759)) (node (lf 4765294659) (lf 139650862153774) (lf 4765294659) (lf 4765294659)) (node (lf 6241787937) (lf 8043744303011894837332) (lf 6241787937) (lf 6241787937)) (node (lf 3244349) (lf 5903633721598635327502) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1006739467) (lf 3473789) (lf 7674539171474529533974) (lf 1006739467)) (node (lf 12416524453) (lf 810734799445983262) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 1144031965176578100) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958119) (lf 1022407285298987028) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 9060319278) (lf 8191291202118238208026) (lf 14161207443)) (node (lf 103915996995749) (lf 954857684640055340) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 981890277923356730) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072827) (lf 1022435873675477028) (lf 2072827) (lf 2072827))) (node (node (lf 120407194820747) (lf 119855827861562) (lf 7231970443788607258660) (lf 120407194820747)) (node (lf 139100905971885) (lf 963864884968865836) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369941) (lf 981890278594658368) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 1022438074846249028) (lf 3522847) (lf 3522847))) (node (node (lf 122606218076303) (lf 963886877550231636) (lf 8117423179721670639676) (lf 122606218076303)) (node (lf 954873085387358340) (lf 1135023662652096558) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139018789) (lf 1135024762163855446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359055) (lf 8117261024846317568014) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286731) (lf 3539279) (lf 6936696425724523053070) (lf 286731)) (node (lf 122608365592719) (lf 1035944471588290644) (lf 7969885255928744820796) (lf 122608365592719)) (node (lf 56630687899719) (lf 139652338729006) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 1035947767908565082) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10403029131) (lf 8925921287) (lf 720658406972850198) (lf 10403029131)) (node (lf 3959791659) (lf 810734801056595998) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 1035926877187637300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 1130506870495608852) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122323) (lf 119855827861550) (lf 7010501426313609642016) (lf 46732801122323)) (node (lf 134702591025317) (lf 1135001672419229740) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 113254932774970) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566557) (lf 1130504672680280102) (lf 8389566557) (lf 8389566557))) (node (node (lf 14832378011) (lf 126452897726522) (lf 8117450188125295378468) (lf 14832378011)) (node (lf 35738356244535) (lf 9298140892434703007788) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353243) (lf 1135012667535949888) (lf 16980353243) (lf 16980353243)) (node (lf 3293473) (lf 1022438074980466758) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335443) (lf 3490139) (lf 972855590743572494) (lf 1335443)) (node (lf 12953329809) (lf 1035947770123173978) (lf 8560280146579838173246) (lf 12953329809)) (node (lf 5436416069) (lf 981883680853508148) (lf 5436416069) (lf 5436416069)) (node (lf 1908967) (lf 1022405085738827788) (lf 1908967) (lf 1908967))) (node (node (lf 774698310208405636) (lf 86870479110174) (lf 999881586956959766) (lf 774698310208405636)) (node (lf 130304812884109) (lf 981871586225635358) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465225) (lf 105558217064502) (lf 5436465225) (lf 5436465225)) (node (lf 811059) (lf 1022438071759241238) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 864790088797028359) (lf 990879885126139936) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 927836086473244716) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 981901273039798330) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 124807186710576) (lf 3162371) (lf 3162371))) (node (node (lf 14832607373) (lf 954868683179196480) (lf 8117450189224807006246) (lf 14832607373)) (node (lf 17047216286) (lf 1135006070465789998) (lf 17047216286) (lf 17047216286)) (node (lf 122610245099679) (lf 981902372551442508) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457327) (lf 5903624713299868942348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3408231) (lf 8191327224318187470862) (lf 581639)) (node (lf 774711505958748292) (lf 139654889250940) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 7600923348458071916596) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 1022399588314824718) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 94566926090284) (lf 7674737329858134196246) (lf 3288473615)) (node (lf 35737416622125) (lf 1035914782559535134) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134467) (lf 963883575726948406) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 1130504672277626912) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 139650057429044) (lf 8560145022098342395936) (lf 5972893717)) (node (lf 12953526441) (lf 7822284272944942678060) (lf 12953526441) (lf 12953526441)) (node (lf 977398781112287384) (lf 17046470714) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260685) (lf 1130506872911527992) (lf 3260685) (lf 3260685))) (node (node (lf 52229017165839) (lf 139650862719040) (lf 972881979022753840) (lf 52229017165839)) (node (lf 4362543153) (lf 6711361582) (lf 4362543153) (lf 4362543153)) (node (lf 6376103969) (lf 9298113889528636407886) (lf 6376103969) (lf 6376103969)) (node (lf 3522871) (lf 8117396131735627300876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3473779) (lf 8191201126827155750932) (lf 1253509)) (node (lf 3825541159) (lf 927828389891784734) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 927840485996347444) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 1022425976594284558) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 139649520541740) (lf 8117306067439661121562) (lf 1543675923)) (node (lf 33538930286629) (lf 1144031963700183070) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307530389) (lf 139652607197238) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443449529) (lf 1022408385884373028) (lf 16443449529) (lf 16443449529))) (node (node (lf 50031738740763) (lf 17046741046) (lf 7010510435711887654948) (lf 50031738740763)) (node (lf 35738221977645) (lf 927836087949836332) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029609626) (lf 1144027567935307840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 1022438074309378108) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615255) (lf 17046274055) (lf 8191210153817619808312) (lf 88521357615255)) (node (lf 13624729795) (lf 6711509038) (lf 13624729795) (lf 13624729795)) (node (lf 663585) (lf 8486484175180238897236) (lf 663585) (lf 663585)) (node (lf 3342661) (lf 7305586271203111387150) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 7969714093854136991758) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 139652204896340) (lf 8191291220809935880252) (lf 8191210140627843104910)) (node (lf 118211393151171) (lf 126450683117614) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 1144040763819868250) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 810734803271188510) (lf 7231844335302459260950) (lf 11476787339)) (node (lf 11611234467) (lf 86866519310366) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 1144040761269731380) (lf 122609573945543) (lf 122609573945543)) (node (lf 15973843176) (lf 1022438071625023508) (lf 15973843176) (lf 15973843176))) (node (node (lf 83418980840614172431630340) (lf 126452897726510) (lf 747685502295261216) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 6711509050) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 1130507971215212582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684845197) (lf 17046126597) (lf 846767993437683750) (lf 12684845197)) (node (lf 35738356211743) (lf 139649520271404) (lf 35738356211743) (lf 35738356211743)) (node (lf 6376087639) (lf 1144052856703123520) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 1022438075651555408) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3408225) (lf 7010609502809062080526) (lf 1089541)) (node (lf 11208532131) (lf 139652607565914) (lf 8191345268403510935620) (lf 11208532131)) (node (lf 7047094345) (lf 139650056765492) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1022420478901846028) (lf 893027) (lf 893027))) (node (node (lf 81604190059559036492267526) (lf 139648581017630) (lf 7010609507207108591638) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 139648580403230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791167120) (lf 105559827677238) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007267) (lf 124804904910874) (lf 2007267) (lf 2007267))) (node (node (lf 711652314142883974) (lf 927840488345157684) (lf 8117396142730743578656) (lf 711652314142883974)) (node (lf 93696104730988573316399126) (lf 864785690750566444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 972895731106496662) (lf 139652204494906) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3482023) (lf 124807723647024) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853200012) (lf 981890277923356677) (lf 8117540261217354580006) (lf 990895282853200012)) (node (lf 35738356228129) (lf 5100716078) (lf 35738356228129) (lf 35738356228129)) (node (lf 140202699579599) (lf 139652338729036) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211569) (lf 7231844329804901122060) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3539303) (lf 6789077440436839301140) (lf 1630343)) (node (lf 1368103) (lf 6641602572536254922782) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 864790091213045812) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1130491476929937422) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 954857687928700972) (lf 8191291199919214952470) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 8043708244528061857822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1135020364117164086) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 1130507970812559392) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 105562176487478) (lf 8117459193125526880288) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 8486367059599694495788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 927847081589702720) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 1022438074040942648) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915351) (lf 116557158711372) (lf 936856480001851440) (lf 52228882915351)) (node (lf 106115691421857) (lf 105558217064494) (lf 106115691421857) (lf 106115691421857)) (node (lf 778321) (lf 981897975176052814) (lf 778321) (lf 778321)) (node (lf 3309881) (lf 7969876222341210996748) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3449251) (lf 8560280123490093989908) (lf 1384593)) (node (lf 7046766629) (lf 86868129857566) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 8043735278220454035508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2072813) (lf 1130522263255973902) (lf 2072813) (lf 2072813))) (node (node (lf 5570224147) (lf 8925921326) (lf 8191201130125690634266) (lf 5570224147)) (node (lf 93089501971846011145191444) (lf 1134993975838277662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 1135033558256894006) (lf 119311307415701) (lf 119311307415701)) (node (lf 16376332472) (lf 1022420480512458788) (lf 16376332472) (lf 16376332472))) (node (node (lf 10404368998033136959498) (lf 105562176487482) (lf 828752495148138532) (lf 10404368998033136959498)) (node (lf 11658900736126696718380) (lf 7896161321232462676012) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6241869909) (lf 9298113881832055013440) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 1130522266477199422) (lf 3162395) (lf 3162395))) (node (node (lf 122606352326807) (lf 981897977524863054) (lf 8191291218610912624696) (lf 122606352326807)) (node (lf 55531042021443) (lf 981897974504865838) (lf 55531042021443) (lf 55531042021443)) (node (lf 843875) (lf 139652204626004) (lf 843875) (lf 843875)) (node (lf 3260743) (lf 8191029986742780477454) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 6936714440123032567822) (lf 1597573)) (node (lf 4362346527) (lf 117656804687958) (lf 8560289152679581302844) (lf 4362346527)) (node (lf 8486466154191170060422) (lf 139653412601902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 139654889177188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 864777998933950494) (lf 8117288050842128351254) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 86868129923102) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 113254932627510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15839592656) (lf 1130494776001740822) (lf 15839592656) (lf 15839592656))) (node (node (lf 14295408787) (lf 17046757422) (lf 7969741125347505913888) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 7896017206044386557996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 954876376337989690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548160517701820) (lf 972868787232243750) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12684894357) (lf 105558217064453) (lf 6936804525309719674918) (lf 12684894357)) (node (lf 34638576082975) (lf 98959670804526) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376054815) (lf 1135020364117164108) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1022439175700070488) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3514795) (lf 7969849201842958352398) (lf 565253)) (node (lf 8338730055520019054755) (lf 138547391594596) (lf 8117540284307098763344) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 954862082686664756) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022431474018287628) (lf 909411) (lf 909411))) (node (node (lf 711647915559436422) (lf 810742499852582956) (lf 8117414151631694954518) (lf 711647915559436422)) (node (lf 26941189316623) (lf 8043645194133278556190) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 113254932774966) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1022407286104293408) (lf 2056403) (lf 2056403))) (node (node (lf 963857191810515078) (lf 98964972798004) (lf 7969840204539308245024) (lf 963857191810515078)) (node (lf 31339772813337) (lf 963864884029112364) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 1135024762163740730) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 124808529051696) (lf 3178761) (lf 3178761))) (node (node (lf 18144022454295) (lf 105562042564672) (lf 990893079265738800) (lf 18144022454295)) (node (lf 4362592289) (lf 138546787041326) (lf 4362592289) (lf 4362592289)) (node (lf 1144036915530088654) (lf 139652607197260) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3375413) (lf 8191093036038052151308) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598057) (lf 3457387) (lf 7231844334202947633172) (lf 598057)) (node (lf 92370185240710) (lf 7822194193255813709854) (lf 92370185240710) (lf 92370185240710)) (node (lf 13893197963) (lf 954862082686812212) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 137998239137806) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 94564711235589) (lf 8560280124589605617686) (lf 9731956877)) (node (lf 3691421747) (lf 1144027565653606430) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 1135023662652096566) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549845) (lf 1022431475360464928) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 116557292929078) (lf 8117540257918819696672) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 954857684640301100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 105559827775552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 1022421581634715708) (lf 3326223) (lf 3326223))) (node (node (lf 34636696838159) (lf 119855827861580) (lf 1044943972181000240) (lf 34636696838159)) (node (lf 106115624304800) (lf 105559827677230) (lf 106115624304800) (lf 106115624304800)) (node (lf 761945) (lf 139651801972814) (lf 761945) (lf 761945)) (node (lf 3473723) (lf 8191345237617185357836) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646761) (lf 3391869) (lf 7010456384819777716246) (lf 1646761)) (node (lf 11342766245) (lf 810734797969588254) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 8043744285419708792884) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1130525561790906382) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 105562042269742) (lf 8191210137324945391642) (lf 14161191059)) (node (lf 103916265447603) (lf 810742494416715820) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002018649834406084) (lf 927847081589604410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 1022424878559035428) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 116557158711354) (lf 7305739405685070168100) (lf 14698111123)) (node (lf 12953559213) (lf 9298113870836938735660) (lf 12953559213) (lf 12953559213)) (node (lf 68725718605909) (lf 8486466149786613104704) (lf 68725718605909) (lf 68725718605909)) (node (lf 3440927) (lf 1022431477776384068) (lf 3440927) (lf 3440927))) (node (node (lf 105014032031895) (lf 1135020364855738446) (lf 7305766440476973973564) (lf 105014032031895)) (node (lf 97926090784102505085681668) (lf 963886874261880878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 981902373222563926) (lf 1859779) (lf 1859779)) (node (lf 3440973) (lf 7305604285601620901902) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 7674593210272011567118) (lf 1597575)) (node (lf 12953329823) (lf 139652339130454) (lf 8191291221909447508030) (lf 12953329823)) (node (lf 4899528773) (lf 98961147215924) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1130481581190922252) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 963857190736281630) (lf 6936723451720333836310) (lf 9887797105876965343236)) (node (lf 90673421238059478307651620) (lf 86866519343134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125265038) (lf 6711361590) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958515) (lf 1130506870629826582) (lf 958515) (lf 958515))) (node (node (lf 7822230218758660702340) (lf 98964972453940) (lf 846764694902800416) (lf 7822230218758660702340)) (node (lf 34638441930775) (lf 1144013272941756460) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 1035941170838618170) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204511576254) (lf 1130525563401519142) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14832607393) (lf 927847085280706624) (lf 7674692302657953431590) (lf 14832607393)) (node (lf 17047224511) (lf 927840484519739438) (lf 17047224511) (lf 17047224511)) (node (lf 52232909873183) (lf 116554944118860) (lf 52232909873183) (lf 52232909873183)) (node (lf 3457325) (lf 6051171644292049518604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3457381) (lf 8117450176030667472910) (lf 1613957)) (node (lf 55528894341157) (lf 1135033558861054054) (lf 8560280160873489334360) (lf 55528894341157)) (node (lf 15638012101) (lf 1035926877187293236) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 1022439170599796748) (lf 614443) (lf 614443))) (node (node (lf 927828394254614662) (lf 94566925942828) (lf 8117423158830949711894) (lf 927828394254614662)) (node (lf 61027123585063) (lf 954849988058906654) (lf 61027123585063) (lf 61027123585063)) (node (lf 14698586323) (lf 6711509046) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 1130494776672829472) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 1135006071070359604) (lf 7674701306558673305632) (lf 3825410071)) (node (lf 106115288703145) (lf 1135001672419328044) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384969) (lf 1135026961187029050) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 138003473989680) (lf 3293449) (lf 3293449))) (node (node (lf 18144022421519) (lf 1135012667535654917) (lf 936852081955274800) (lf 18144022421519)) (node (lf 35738221944865) (lf 113254932627502) (lf 35738221944865) (lf 35738221944865)) (node (lf 1144036915261587614) (lf 1135033558256894028) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3408183) (lf 990868890009862156) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3482023) (lf 8191075026037589147668) (lf 1253511)) (node (lf 126455045701766) (lf 1144008873955655710) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132458688581) (lf 1135006070465986612) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023323630321834) (lf 1022421578547707918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 1035922481355735084) (lf 7674566195271317061658) (lf 14026940557)) (node (lf 12148170915) (lf 9298113863140357341214) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632852) (lf 1135024762163740726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 1130524463487221792) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 126452763508790) (lf 8560280130087163756576) (lf 14563942553)) (node (lf 68723839311931) (lf 1035922479140929580) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610379350171) (lf 8043708263219759530048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 1130512370738184252) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550798358) (lf 138547391594572) (lf 1044956066809086000) (lf 86441664369572614550798358)) (node (lf 97322144410151951708749891) (lf 113254932774958) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 761889) (lf 963886875201421396) (lf 761889) (lf 761889)) (node (lf 3350935) (lf 6124994650483552600078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3506557) (lf 7969687076654419230742) (lf 1812045835)) (node (lf 15637749925) (lf 7600869293167915466782) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 981883681524891700) (lf 43435743043599) (lf 43435743043599)) (node (lf 2089199) (lf 1022408384810631188) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 116557158711342) (lf 8191327230915257237530) (lf 12013756563)) (node (lf 103915996995733) (lf 963864884029014060) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 105559827677242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 1130522264732368932) (lf 2089211) (lf 2089211))) (node (node (lf 981871590588432522) (lf 6711361541) (lf 7674692301558441803812) (lf 981871590588432522)) (node (lf 16980091061) (lf 8486466138791496826924) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 8486484164185122619456) (lf 8389369933) (lf 8389369933)) (node (lf 3178785) (lf 1130524465903140932) (lf 3178785) (lf 3178785))) (node (node (lf 122608365592731) (lf 981901276059746388) (lf 8191210156016643063868) (lf 122608365592731)) (node (lf 116561454579844) (lf 139652204494894) (lf 116561454579844) (lf 116561454579844)) (node (lf 107598678076773038304280644) (lf 139652338843734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408207) (lf 8191048001141289992206) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 548875) (lf 3375445) (lf 7010483402019495477262) (lf 548875)) (node (lf 7010483411371519295630) (lf 1135023663256404052) (lf 8191246184813662093372) (lf 7010483411371519295630)) (node (lf 56630687948871) (lf 119853479051310) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127239) (lf 1135026961187111002) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 11476770955) (lf 774706006252159006) (lf 6789122477532624715798) (lf 11476770955)) (node (lf 3959808043) (lf 9297969747952281223198) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644899552838074382) (lf 1135006070466183220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927441) (lf 1022424877485293588) (lf 16040927441) (lf 16040927441))) (node (node (lf 46732801155093) (lf 8926298158) (lf 7231862355198526914592) (lf 46732801155093)) (node (lf 134702591025301) (lf 139649519829036) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317923927) (lf 116553870311482) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566525) (lf 1022420480646676518) (lf 8389566525) (lf 8389566525))) (node (node (lf 10403094669) (lf 138546787074053) (lf 8117540260117842952228) (lf 10403094669)) (node (lf 35738356244527) (lf 1144034163662995500) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980353237) (lf 139650862448704) (lf 16980353237) (lf 16980353237)) (node (lf 3359011) (lf 1130524466037358662) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597587) (lf 3539291) (lf 990869989521489934) (lf 1597587)) (node (lf 864779649745617040) (lf 1135026961791287386) (lf 8117459212916736180292) (lf 864779649745617040)) (node (lf 5973286981) (lf 98962757828660) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 1130491476795719692) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 1134993975837704197) (lf 6936804516513626652694) (lf 1171471)) (node (lf 1062952877763674276) (lf 86868129955870) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448841) (lf 927847081589604406) (lf 5436448841) (lf 5436448841)) (node (lf 679987) (lf 1130524462816133142) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 864790093561856052) (lf 999887084515098656) (lf 84023517546404981246148614)) (node (lf 65425170161703) (lf 94564711317548) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 116554944118842) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 138001326243888) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 963875879145439237) (lf 7969930279830390702118) (lf 846764701211852940)) (node (lf 1581121) (lf 139650056749102) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 117654455763020) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506479) (lf 8117243009348296425484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1171591) (lf 3424615) (lf 8191345238716696985614) (lf 1171591)) (node (lf 810740302977712260) (lf 139654889177095) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 7822284277342989189172) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1130485979371716622) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 94567060308012) (lf 8117459187627968741398) (lf 5435957263)) (node (lf 26941189365777) (lf 1134993975838081054) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 981897974504865846) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 1022420480244023328) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 8925954102) (lf 7969876233336327274528) (lf 3825475609)) (node (lf 12953526425) (lf 7896071249239915102252) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 1135033558256894010) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 1022421581366280248) (lf 3293453) (lf 3293453))) (node (node (lf 52231030448159) (lf 139650862153735) (lf 990896377800671280) (lf 52231030448159)) (node (lf 4362543137) (lf 126450682773550) (lf 4362543137) (lf 4362543137)) (node (lf 6376071249) (lf 963883576666538062) (lf 6376071249) (lf 6376071249)) (node (lf 3178809) (lf 7010609501709550452748) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384581) (lf 3506547) (lf 8560172037099036901396) (lf 1384581)) (node (lf 7046766631) (lf 954849988058660894) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 9298086853637220974644) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 1130512367651176462) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 139649520558124) (lf 990876586591256602) (lf 1812111379)) (node (lf 33538930286613) (lf 9298140884738121613342) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 126450683117622) (lf 121510330785941) (lf 121510330785941)) (node (lf 15638143161) (lf 747687706351681572) (lf 15638143161) (lf 15638143161))) (node (node (lf 50031738707987) (lf 17046093831) (lf 7231871364596804927524) (lf 50031738707987)) (node (lf 68723839311925) (lf 8486430109994477797420) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224362949183415074970) (lf 7896161332227578953792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 1044959920737026108) (lf 3227927) (lf 3227927))) (node (node (lf 122606352326811) (lf 17046757452) (lf 7674728341350577111096) (lf 122606352326811)) (node (lf 14161600707) (lf 126450682921006) (lf 14161600707) (lf 14161600707)) (node (lf 12986931216839938277408) (lf 9298140914424935563348) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 3162439) (lf 7674521152677973508110) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 8117288046444081840142) (lf 1138821)) (node (lf 8191210140627843072142) (lf 139652204494855) (lf 8117540273311982485564) (lf 8191210140627843072142)) (node (lf 127008023109831) (lf 138546787418158) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 1144052858447954010) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 810734803405406238) (lf 7305631311597431685142) (lf 13624270987)) (node (lf 11611234443) (lf 927828389891850270) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 1144052855897817140) (lf 114912858267791) (lf 114912858267791)) (node (lf 130857723298000) (lf 1022401787874983958) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981059645083369476) (lf 138547391594542) (lf 6789149504627947126816) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 810742496027377708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907527) (lf 126450682921018) (lf 65427317907527) (lf 65427317907527)) (node (lf 1139548161054703836) (lf 1022424878693253158) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14832328845) (lf 17046741050) (lf 972868784883105830) (lf 14832328845)) (node (lf 35738356146207) (lf 9298194935630231552044) (lf 35738356146207) (lf 35738356146207)) (node (lf 6376087631) (lf 954876376337989708) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 1044959922079203408) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3440993) (lf 7674692289463813898254) (lf 106501)) (node (lf 12013838499) (lf 126452763508836) (lf 8560280149878373056580) (lf 12013838499)) (node (lf 7047159881) (lf 864790088797077556) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 1022424876948422668) (lf 1007725) (lf 1007725))) (node (node (lf 81605370651179753903570950) (lf 139648581034014) (lf 7305757412386998288406) (lf 81605370651179753903570950)) (node (lf 1062952877763625100) (lf 864777994974527518) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 1035933474257109046) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1022420479841370138) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 954862086109429812) (lf 8191183119025716002848) (lf 7895918115861830975622)) (node (lf 1515577) (lf 94563100737580) (lf 1515577) (lf 1515577)) (node (lf 999917878962077846) (lf 981902372551442490) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3514795) (lf 138001863180336) (lf 3514795) (lf 3514795))) (node (node (lf 990895282450497676) (lf 981890280809250880) (lf 8191345251910836518950) (lf 990895282450497676)) (node (lf 4362592313) (lf 113254932594734) (lf 4362592313) (lf 4362592313)) (node (lf 122609976598687) (lf 119853479051340) (lf 122609976598687) (lf 122609976598687)) (node (lf 3244337) (lf 8117288045344570212364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204817) (lf 3309929) (lf 8117243013746342936596) (lf 204817)) (node (lf 56628540203047) (lf 774706001218994206) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 9298023803242437673012) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 1022408384407977998) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 954857684640038919) (lf 8117540252421261557782) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 927828391368441886) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972369477) (lf 139651801792566) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072821) (lf 1022424878290599968) (lf 2072821) (lf 2072821))) (node (node (lf 10805780631) (lf 8926101558) (lf 7969930276531855818784) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 9298023798844391161900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 954868679756578880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1130524465097834552) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870927) (lf 116557292929100) (lf 990899676335603760) (lf 34636696870927)) (node (lf 106115691389089) (lf 927847081589604398) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376005665) (lf 9298140911126400680014) (lf 6376005665) (lf 6376005665)) (node (lf 3359035) (lf 8191237151226128269324) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3187075) (lf 5903651740395191353366) (lf 1646737)) (node (lf 3825606697) (lf 1035914782559289374) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947084) (lf 954862083760619572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941677) (lf 990869989991612430) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 9060139054) (lf 7674701303260138422298) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 139648580747294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 139653412601910) (lf 134704738771093) (lf 134704738771093)) (node (lf 134155989614776) (lf 1130506871569350692) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10671579283) (lf 8926101562) (lf 990882084149395492) (lf 10671579283)) (node (lf 106115557138605) (lf 8043735273822407524396) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241869901) (lf 1144030866470240320) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1130524465500487742) (lf 3244315) (lf 3244315))) (node (node (lf 105014166282383) (lf 113258623959118) (lf 8191345261806441168952) (lf 105014166282383)) (node (lf 55530505183301) (lf 113256409186350) (lf 55530505183301) (lf 55530505183301)) (node (lf 811075) (lf 9298194957620464107604) (lf 811075) (lf 811075)) (node (lf 3342663) (lf 5903651735997144842254) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 6936723447322287325198) (lf 1138823)) (node (lf 10625612834976808763408) (lf 1135024762768031830) (lf 8117459209618201296958) (lf 10625612834976808763408)) (node (lf 8486466157489772093574) (lf 139654889177134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071984270166999238) (lf 1144052859253260390) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1155085) (lf 86870478913566) (lf 8191075027137100775446) (lf 1155085)) (node (lf 26941055082509) (lf 1134993975837900830) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 116553870164022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974965) (lf 124804636475414) (lf 974965) (lf 974965))) (node (node (lf 12147957909) (lf 98959670804485) (lf 8117315077937450762272) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 8043591158634331406380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 963883575726948410) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9335178535360133824700) (lf 1130522264866586662) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832378005) (lf 105562042368064) (lf 8560118003799113007142) (lf 14832378005)) (node (lf 34638307647519) (lf 98959939239982) (lf 34638307647519) (lf 34638307647519)) (node (lf 6375989279) (lf 139651801792588) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 1022439175968505948) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3375461) (lf 8117423154432903200782) (lf 1155205)) (node (lf 1351717) (lf 138547525812324) (lf 8191327260602071187536) (lf 1351717)) (node (lf 15638012103) (lf 963869282075623476) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1022435872064864268) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 810742494416699399) (lf 8191201127926667378710) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 9298023791147809767454) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586627) (lf 116553870311478) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1130493677161185312) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 98965107015732) (lf 8117414157129253093408) (lf 1253401)) (node (lf 94298575369917379513745432) (lf 981879282807029804) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385289) (lf 139652338729018) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 124809065988144) (lf 3211529) (lf 3211529))) (node (node (lf 18144022454287) (lf 105562176782400) (lf 999900278654697520) (lf 18144022454287)) (node (lf 35738222010417) (lf 17046093870) (lf 35738222010417) (lf 35738222010417)) (node (lf 1004422578034032798) (lf 126450683117644) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424565) (lf 6936723446222775697420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3506539) (lf 7305631310497920057364) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 8043555122140730982430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 963869282075770932) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 1130504671069667342) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 94566926286892) (lf 6789122479731647971354) (lf 10805715087)) (node (lf 3959857203) (lf 8043735266125826129950) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 139652204494902) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 1022435873407041568) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 119855827861558) (lf 8191327234213792120864) (lf 12416393365)) (node (lf 1548349) (lf 963864884029259820) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1135012667535753280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 1022424880169648188) (lf 3178773) (lf 3178773))) (node (node (lf 52228882882575) (lf 8926298188) (lf 990906273405468720) (lf 52228882882575)) (node (lf 106115624272032) (lf 1035933474257109038) (lf 106115624272032) (lf 106115624272032)) (node (lf 6241853473) (lf 9298194954321929224270) (lf 6241853473) (lf 6241853473)) (node (lf 3506491) (lf 7969660050658608447502) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7231817313704694988822) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 810734798238023710) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 963869283015376948) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 1022405086275698708) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 105562176487470) (lf 7969876230037792391194) (lf 10403111059)) (node (lf 101716973740197) (lf 94563100639276) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 954868679756480570) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007707) (lf 1130511269615927332) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 116557292929082) (lf 8117396144929766834212) (lf 14698111115)) (node (lf 16980123837) (lf 1144030865128063020) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605901) (lf 9298122889031309770816) (lf 68725718605901) (lf 68725718605901)) (node (lf 3473695) (lf 1022435875822960708) (lf 3473695) (lf 3473695))) (node (node (lf 122606218076311) (lf 139651802243150) (lf 7674701321951836094524) (lf 122606218076311)) (node (lf 97926681115941660810297348) (lf 981901273039798318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 9298140915524447191126) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 7674539167076483022862) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 7969741115451901263886) (lf 1204363)) (node (lf 106113677910169) (lf 119855693725786) (lf 8117540274411494113342) (lf 106113677910169)) (node (lf 5436416071) (lf 927840484519755828) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 1022398488668962828) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797121270329483268) (lf 981871589245796382) (lf 7305658333195195957270) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 927828389891883038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092016033906830) (lf 126450682773558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 1022421579084578838) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 98965106671668) (lf 855771894291759136) (lf 1237015)) (node (lf 65425170178103) (lf 94561892745260) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610110881991) (lf 1135020364117164090) (lf 122610110881991) (lf 122610110881991)) (node (lf 1148555359906676926) (lf 1044959919260631078) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12684796045) (lf 927847085414924352) (lf 8117414160427787976742) (lf 12684796045)) (node (lf 139650863194270) (lf 963869282075574318) (lf 139650863194270) (lf 139650863194270)) (node (lf 52232641437727) (lf 1035944469373550668) (lf 52232641437727) (lf 52232641437727)) (node (lf 3522861) (lf 639588116121894924) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3506533) (lf 8117459183229922230286) (lf 122887)) (node (lf 88253503491431971867082756) (lf 1135033558995271782) (lf 8560289170271767347292) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 1135006070465839156) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1130525561656688652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 94567060160556) (lf 8191210135125922136086) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 963857187447865374) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916739) (lf 126450682921014) (lf 14295916739) (lf 14295916739)) (node (lf 1126034062429536434) (lf 124805307564064) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 5972893719) (lf 1135006071204577332) (lf 7969849211738563002400) (lf 5972893719)) (node (lf 12953526453) (lf 139649519927340) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 139652607197242) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 124809468690480) (lf 3178765) (lf 3178765))) (node (node (lf 34636831121431) (lf 1135012668140126272) (lf 990895278289027120) (lf 34636831121431)) (node (lf 4362575921) (lf 116553870164014) (lf 4362575921) (lf 4362575921)) (node (lf 6376104025) (lf 139653412601932) (lf 6376104025) (lf 6376104025)) (node (lf 3424567) (lf 999876089398820876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3359091) (lf 6125057704176870785044) (lf 1384583)) (node (lf 1384489) (lf 86865042849822) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 139650056945716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1130507969604599822) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 1135001672419213317) (lf 7969714100451206758426) (lf 14027071633)) (node (lf 12148170899) (lf 8043744273325080887326) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 139652338729014) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 1022439171941974048) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 126452897726518) (lf 747687701318516772) (lf 14564139161)) (node (lf 33539064504365) (lf 1135001672419475500) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245001371) (lf 927847083066114112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293461) (lf 1022431477239513148) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550798350) (lf 138547525812300) (lf 7010609525898806263864) (lf 86441664369572614550798350)) (node (lf 13356277955) (lf 116553870311470) (lf 13356277955) (lf 13356277955)) (node (lf 729169) (lf 9298122900026426048596) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 675618012652552206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 8117261029244364079126) (lf 2885787659)) (node (lf 15637881001) (lf 7822230222052832739358) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 8486484157588052852788) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958095) (lf 124804502257684) (lf 1958095) (lf 1958095))) (node (node (lf 14161240211) (lf 117656670355502) (lf 8191345245313766752282) (lf 14161240211)) (node (lf 103916265447589) (lf 981879282806931500) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1035933474257109050) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 1022438072698765348) (lf 2056411) (lf 2056411))) (node (node (lf 10805797013) (lf 8926298170) (lf 8191201135623248773156) (lf 10805797013)) (node (lf 16980091053) (lf 9298122878036193493036) (lf 16980091053) (lf 16980091053)) (node (lf 68725718556749) (lf 9298140903429819285568) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211553) (lf 1022439174357893188) (lf 3211553) (lf 3211553))) (node (node (lf 105014031999119) (lf 116557158842452) (lf 8560145037491505184828) (lf 105014031999119)) (node (lf 116561655931012) (lf 981902372551442478) (lf 116561655931012) (lf 116561655931012)) (node (lf 107598678076773038304280612) (lf 9298194958719975735382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440975) (lf 6125039686479826386958) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p30302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193435586290d162c6621f86e891b33d1446c8ec51cda196432686910d1a189437392fd1d0a3d6406e82ab24fa0cfc58c930d18752c661b08b18a4fb33f41b18b4a9eb33d644da89b700ed3d6619f8f5924ea25fc1b089349eb326041b089369d0b1bf47b19307262249f47848e851462256c12789089d0b3d8c35a86ab24ea4a6401e8e851eb213ec26b89fea623037c2f18ec8a61f037c03b4f45a5fa0e9c98748d99cda23647a29311078a3c9a988ce6d1d8a1aac375862b0c521bf43268691262e4c1c988821107b14c5e51a8a371b0a4c5c03b48d99cda3b1435586eb0c5618a437e931b263223641b08e14a6370efc1dd8f22a633193467e898112fe4c6246cc6b70cb219343558b19062200e446c8a371b0a4c6603b8691262f037c1ec48d9807219641b188d9136e2d2c98a807691b300e498b88d900ee08941ec53178cb20f640c982aa963324dc643893506c601dc58c931581460aaa762ce6d1d894c361b58b389d8b1bf470a86fd1d8a057c0ae872107b2361a762c6fd1a8a1aac376834302b60d1c6448d8706c23c9c1e48ec89cdb1aac97e8e6d0dd61bb4312930d262e05747628ec1078a1aac376815d0dfe1bf47048e131b0e15c498a838307ad4c5e9868e6d25fa193434893118d561bac314862b0dda1bfc37e931101be12ac7048dd50ae2163c76e8ee10b1214ec2da53118dfa4c02986c2110d5639b437586250c5218ac37692fd06ae1bfc37e86f3262238246a28e130ae24c341eb8383262a4c042558dd51b7619d43338c1119d60a1c16c86dd049e1cb41a653158dfa35141ab86f30a7e150c6fe8ded09621b6c362927305b233aa986c64d0d2128865108a1f00ed39b697e86fd260609fc31486250dce4c3498a93070c9a0f2c34886fd14764c0406c85e304b630447368f6d05763c5a98ac6fd26220f2c1e88ecd1a8a33ac989c39118214c4697e930f8dfa4c1a986c6fd02b60d1c986930f26220e7476653118792361a985c6fd073a4c2a987c15b26061b9c76085e31e714c3698683b3076a3b02986c6fd1b0d3c067288f01056e3c32985c25b1e194c267958f0d056a397a983c7211b0d4c1692a87bca6071934346478f90d61e3a980ca39147601da97fc0d900ed4bf637e8e1489ff0d443ba855a89ef13dc35784fe90274b842b3865d09961324147828d00551f661f383df09e91dde37b82d902ca496c2aa87758fb21f7c41345178eee12142ef85e50a2e0784409886d0ee91dde3ff880110da217440987770a2e178c0f0482b8dfa1a0438d481d9056207296fc6df25bd4bee37d86d50b0e1c3a97cc86d1025200e41a8802a5ef1f7c3ec52f58f824bce42e8848a56f18fc95b87d4a5e30fcc8f952ef8cf202ac16282c0a5db1be416c839306994bae2078616a5d3499c43952b58df20e1495a52778df20e240b292e3069e18f493b52e7896a16342a952e58df205942c88556a5c70e2492352bd8bda4af2970c6530d72159a96fc12106594b76203860ca59719b43884853887a01da40fc81f10a64b2a3b6c86f0ed94b6e3c1873b8e76015a3e4c86b0f914b6642988770ff91f3641487cca5af12d428a47338e661e6242ac8550c7d21d633e87188e571cac43a52d591022072419c6d50b0e1c4a3fdc82b0ff51cbe3978832a5a714d428a52d18cfe1972228c45508a200aa967c5ed0c214b362f985f704ad4b2e2a986a30c7d214639988510c7d20963978824a59321dc40f52c78bea17dc01552c5898616942b447f790f61ea642e87f68f4312cc2b985528e5b17b43e887d50e561cb43d0884510aa0b0c308847d0c7d1cc639887a8a5870edc19452c18f4621b442352bf850e0afa926d24d0c7d4af62038610a577059487148159092217440a52b98c7e208c95bc85d10a94ad616c834ca5670a1c16c8354a563154c23792af903a22043f852ad903a4aae44088728f4b21743d252a981de0472953c04b04a94a9619c80570f961cee42d873aa5470f7c2094317807609d41168246861b0c343588316a5431d64438877ea53f130c2b1529d8192085a079c0f501e61afa94dc5190d7d4a6601c815700ed18562f986150cb94a5e1168244a52b1b4c1885293891612b2948c275054d4a3e025827700ed4a362af865ca51721c43d65289809a10dc03b52878be61bf435f528586924a0e3698314a50321dc422478d90e21e3293ec04b24f949fe13a804b045a096293ec259002601da3f3c86f0fcd49ee37a92790aae0d3c40e869d0e6621cc38652798dea1f3c3eb87330e5e21cc41285550aae1a6c318870c83bf0e5405581dea4ef1a9c2ac5275868a0d1c03b5273a4e21c3443987330f9e217c1a6863b0d5149c631686330d520d34937c86310da1f4a936c06b0a8949ae3fc863f0e5e215a934c4b10a6a144a0bdc53d0a5105e60bc817b0055493e26186ff249e15a422b8412a4cf22043e7482b910220aa932c4a3088e11ba921d2430ad11036206802aa4a317ac365866524a1498e37d867106fe1b3c3885261823606aa92fc33f0621497621d86e8a4b705941aa52598dfe130c2d084530ac1495e37f84c30b42114c2b4525590ee1f42929c2d70699494611e8600a49f114c2618568a49b21dc429524b8dee12cc2ba8552a4930f7c21886d107f5491e37b816506a149162bc84daa4871324265802aa483164c22384070901) (ReplayFast.packedGroup 6 0x21b443c490182a201da3b1c86f0ec51d069798822880b21dc43086a88633236420293030c4a18ac30e8e6d0cb21aac18c86ed0e82389c71f801b0e423a1419f8247121a0f2c15389011c9a22fc1b5891e9c9b0d841b188b8921b012c0238e4d130a24344af83912611393637e89150096011c37e8f01049e25a2480c6b500920134296804b008e3d8c72d8f091e4e3d744808e9c9c7f1aac37686c30cc217ac37e86f30d6a196403b927525320d0c0ad84fb09f20fa42b585fd07f220ec014886d048e21e43868357054e0e7459683a926352cb671c8b2d06c22c3271cc36306d630ba480c2b50a162402713c6ab06321bb431586ff0dfa389c71c834724ea4a3c02389150b1238fc7394e399c721c847424e398d561bb403b929902b60ffc73c8ed91da2135c39086fd1add389e35583190dda1b0c33086250c5617ac713475990e21d62713c6ff0dfa1bcc713804b148624544b4824f0bc63c5a713c07724ea0d0c2ee87211b1632cc6b78c511b02340c36e82d906c212cc354870d2556217a3a0ce6d11b24c0c20283190c56187437f80bf01ba037c06c87410b1238fc71347418e8217742ea8ed88e831d04713cf930bc63b723a0c7411c72178c71347418d6a1964355802f1cea3b04726807b1d2a0fa427d81a302360aac764824b05320efc75b809b04d21d0494582d09d2b3b0401786c30cc217ac37986591da217f41fc883b005221b443c870d06ae0a641df82ab013609143a08eb710e209a43d682d09ceb1b0c33085eb0de6196474a85fd107621b443c870d06ae0aac2f183570d6e1aac7bc83f909e200a412283151ce93a5635a86590d560fa427d81a302360aac73ac6fd0bc63ce47b18299163b2c741b08b3e9caf015c04d8657a4fa1cda18cc6250c561bfc373831900b602fc06e80df01b212ac32b853b07fe162473a8e571c7e174476e4e758a4239d428f8e3f1f0d39d671f80451eb23df47538f3d1e9e00d420e813d04de4a9412d8ebc9caf3e6471fc5711e19195e05f805b0dfe1bf42da84171cae38fc98b8f511e823e247708e7500f609bc02286571d5206f474a8753859e02b43d988290ea5195e02d86571d2b0ad412d8f1c8caf09bc05f806b00b60b3c3d988290ea602b40d9813286331b9c312862b0c3a1b0c2f586fd0de6195c29d854300ee01240258e99122a25a452186770dba093c3078f051d2a211418c887710c21aa425a8a1c9ce73cf473982b51e35195e37f84ad0b120ffc32b8077026e05740a98ecd1e1a096c7774f0d8dfe1bf477ec57d1b693bbe37f86fd1d7a3392766c6fd0e4215c47be8ea71e7a3d3c76e8035008209bc067825b1d7a335c1f892a49d7b3c6c75383211e9d195e37e86570c9a011c026805d093e15142d783a51d32012c37e85711ede3c6c7a7831b12d13a6637f86fd1459399e15a88ee9cc703940924e578dfa395c72fc58d0b1e372a72bc6ff0dfa39566fc85931ba1101698186250c5639b432686911d9a101472a4e479c8e15b42b78da09cab397c37e839c9c8f36cc2bc8de69c87054c0964e298f921eba202c6ab0dda1bf437f8a49182e101406c807702ba150c71485890ba2170c76e4e298dfe387424885891dc217747cc4e1d81b212b2202c6ab0dda397c37e86ff1492096c1d38e291dfa101403b80bf01ba037c2558e1d056a3c8c7a085bb0b6a080c29d851f1dde3a6270ec0430dfe1bf47268e571cea38740a382650b7616d401782030a76147c72383ff1cce0c8475e8e62880b010c37f86fd026e14fc0ae815302b2150c7868e4d1cae39547238e751c86033c13283210b6a12340188ced19ba399c20292a49e1b1bfc37e82b51e463b047a08e99018616d42468eef86420ffc7774efd8d561bb47869319095601dc0ae8efc9e1b14fc03b80df1dfb3bf415a85d11d813bf62e88e4c9ddf010c7918ec11e5e3ccc1328147006a3af620e92a49ca3105424f4e298d561bb437e8a491e0a3944391888310521e14777807701ba037c2558e291d7a37640a380ab25393bce29d85889ddf1bfc0ae85431d7a17742c48f1a9cbf1aac3768eef1e563bcc1eb815d01be01dc023804b1cbe3c3415a89109de71aac3768eef1e923cac1e286fd1b193bbe37e83831dde3bcc03b815d07ae3bf2779c38301be0f5c97e4ecd9de63b3297ec6fd1df93db660b83871b193bf66c692fd1a953bce37e8ef31a960e4460b4ef38dfa33c2777c6fd14913b3698186e70c9a1a44312862b11b239b432c930b067e0d1c7778ecd24ea4a3c00d8a3f12c6091c48882a7049e0f2c7864ecd8c9a1a4432c80dd01be0aac1e58f6d0bc63b32777c24b1dde01dc06f8ef29ddf262c4718eef127d3bce12586fd17263bf46478eef86be08f477783cb1de53bf661f823d1dfa178c75b53258dba33c2991c2d705b230aa98ec86d0f7d4c2e98186250c5639b4985931d26454c2e326869101be016c98186250c564c2a991c6fd149201da990c6cb263f21b443186a8a63b01740ad930a8e9721bc3a5531b9e560f247665317a62e3b8298cc6ff0dfa383c6ec85991c054c5e1e48f40a6171bf41ce930b1e563b341e48d8917b2093c6585311a5e61f52986c39119e1205636d8513102a183297ec387182d49f643887409eb33d3c1e38edc9e8b0d7c4714ec586c60d8445a4e858dfa272246cce6d0c9a2364315868c9cdb)) (q (ReplayFast.packedGroup 6 0x403a3e7c6d10a821ba23d1c67f09561a42308c33f061900b6308803900763af401646b58722259212bc8bb11620e4445e42558bda19dc36e884680b3236c45d88b1117a17b433b86dd049e0a1c73a402d863200b47368943063200b47368a390632184401682571cda016400980670f46095448986b51c6208f401d91650f7f093c52047a3805a0c6473689648d6b0e444c742579cda3c12016c2570c22221437a80590026019c1c1802d04aa38c435a88e9126a247449c85eb0cc20a1c16c834d049e1b7433b87d50e5a21743df892a8d6b016403380130632095c3088885005a095471883830dea1ad433487a3120e25fc51782831d9a17b412786dd0cee1f54396885d13de1efe424867f133a183a3d1c25706321844442802d0d6a19a416a86c700b2019c00982551c620e0c37a8039007a17ac11e87a311e2242c142834d0dba1f3c3e9888110da21cc77388630e1a23f4354856b0da212bc27e47a38632095c3088885005a1ad411e85eb0026003c14982910cd21b1c02c806704aa0e0c37a82830f463b343e78881106e1e644398e7d0c020a7c386867d08d2278a3d1c23d1c62095c308888500760c644c1824f22c60f34880803b1dca018c03485e50ba2263c8b4916b0cfa4a4c32e46b580b2019c00982551c620e0c37a86b5120e25fc46b8a2f1d9a17b412786dd0cee1f5472d885d0c3a212430746b5806e00ec35a87a311611ad61c187bf0d69211e127860e8f7f0164033801304aa38c443a83990cc20b541c186f5128e0a1c76687d310da1efc42388db110e093c36e86770e5a4b7c46485ad11a1251e01b803b0f4622f2442c03700760d5c1578ec5123a0b1e1b588bc805b3c0448c866907060e9c37a802d0d8e251c4ac888511da0a1c16b8ecd0bd608f43e78881106e1e643da85ff0c020a7417782f304e210a41638f0982864a92399c7330f9d3c1601b803b0f462392780c03700761e8c45d46b59472239472d8eb70c3a1ad45204ef78bd620dc3da85ff05de1874777c32f0dd53b9e36186610bd61bd441b87b510e6180417984d90e1938c62f98e309cfb17ac41b85ff133b1874346494ba2e642641909162903f1ee43cec85d0f39184612b86f5007200ec30886ad0be61aec40f8721136a23d44b589b9133a248c33086c3062a0c4c4a58357065e0e4416c824f0dba1c34194931d10f1267635c86ad007200f42b584fd132e15fc4d14861889a492a40fc6110be621844dc88f500b2019c9668065007200ec171894b0692093c7818e7d05d23b92308c25706321bd402c801300ce09547188721136a23d44e2896b129626e42f5866110ea39b414386770dba093c2c5839b1c4e16cc2d589a9133a26bc203844d0ae2207c94086109d9b0a1c9294e318c4a38c275bc6251d4f19ec3464e999d3247fa400c85d10013a662fd91f29ce700e401b8011001e06c40d388d98aba05f235ac6610bd61b1c37a898f0d6a244c14382d7069a1f3c440883710e617f4386845d13c5218639082568d6f146c35f46b5931e244c14382d7069a19dc95b425784ae1ab435d86b70d6a24f4430890e8d6b00e401d86b490c33a6475b47d1847a3b32268c23d1d4d095e73988d90c4a28f430e803d146a17ac01c8059002600ec0338319121e095c33b86b70fa2258436e824f1dce459c82f860f108a21dc43084d1067e0c341e6898907224592268c625147a258436e8a350bd60044009893d0d960b5435484af09a2281c3688ee185c21afa3e8c8d90c4a28f433b861d146a17ac01c803b12c21b74127860f108a21dc3e88ee1127a1b4c19f830d06260d5c16989891db31be41438ed89dc300dc01d823d05aa238415482af05020d5c4c486f91db30e441a64e95a5ea3a52768c03900763af2766c6650bd61b2c1b282d5066217fc764c2ef107b20f442e87b89d830a14754c35b256939ce01c803b121e39cc7548eb7127a3af619f837106193ade46c8625147a19dc30e8a350bd61b2c4b086dd049e183c4218881106e17fc33189dc9d5339cc033805911b218940098257121e28f401d89bf12c2093c88083c922bd3a9e36585eb0cca0b1414183650bfe0a7474ec83b10da1e6a739c8d90c4a28f448786770c3a28d42f5803900761adc74c893d0da60cfc186831312c20d5c1b782d30dba093c47089890c1e0a0c37c83911ce53a6651a823d108e238273ac60f1ce74c441a64847807600dc3d1c375055d1ade46c8625147a243c33b861d146a17ac18c89bf1ce6258436e824f0c1e2114423887710da1f443d18e7511c20b1435b4e9585aa0cc41944e898ca21a42742c7a50fa939e693786a89ceb00dc01d82a9055e0a041ab8989256a258232bc65700ad39ce1c18a451cdb19f438d4e5b806e00ec3468651055138fe11e91629c6319ec30c4e278b6221d246cca450de719f434646b785060afa32cc4bd0b0613f2326c84710da1ffa18cc319006e00ec98188d90cb20aa432646b5867e0c4a326c6fd13c6193452246ab8a7614a2326c663007200ec01e861d0dfa1adc35a86ab0c9a283427e84fb0ad61b9c18988e50d8617ac37e86f312860dac11e870d121a17fa48fc85d107919363618661007200dc01d803d0bd61bcc35b86ab07e615fc2fe8e311d123bdc41d886d10f21c341ab829b05d60c5445a43198c9a0c64348473990d61ce402b490d9076) (ReplayFast.packedGroup 6 0x4ca99ac4b5050e1dda3ddc7bb0d514cce13b825aa6631b6408d84f8a65f12ec27c4e299c520b42996d0d1037a4112995c14f02594ca61ad828506a1023604680bca64f056c03b531b87c60fea98cc6810e314c5e366931ea617247c2fe53098dd2185c29984010a254c0e30e86e8a5fb12f427a52eb87be1042973c6630a6a1b24258857925c30fcc26d846b0f52203296ec8170fc14b6625d84f4a5671b3c96c47cf8a7a01d4039806f0da212ec3e79289087a4aca96cc3770b0a1c4a966c8250fc14b2e1f9916aa58b022c05a52b389f614b4077812ca56305440965161925605440969161004e104a956c51325574be441052a9a53a155a952c23d11054a8e04580bca2b344543059158a53f015c3d982cea203198c880516b8ae645ac3d0529da55a1c3294bc6690e1949161f9853509621b249225293824e4a2e3b18728a503022c05b52738ade11244275271897a1582937c56f247d496e2fe925389b6493e407883e90cb128c432524981b202ea904c44d2412492a921c8011045490625a8577247f11242a952099046200424151b384de4a928c4c6cf0dd545d62599173889a154a8b5c4db101620828b4c0f70259459602b87b305a145862978529098e04b28afc4c30ac144061f985fc9ef319843864f59850e0d5277bc6850e313b363ff92f90a25398e141883a892f193c24b4e3987be1052713d24d1089221630e86ea8f4311243d048838d963bda02cc25700b1145e2cb85168e5b19e43964753818a1d4a409c6ff102513fe37c84fe91031bdc95848778dea49ca438c2851ef121be0238f5888ab005c22a48158bda20523bbc3930eed21b637f92428c5f18bc938486b8db64b72434c04d249d219e37c925a90cb19d4920485f86d238e242ec6ff1109216e37c8ecc90b3010473148558dfa389a157c66f055d213e37b92e6908705441a4483987224aca3d0c6f70f410d4637c83508bfb17ac2fe410980620422306c5ed0c1908fe019823e87eb00d41fa43f7806a0fda04dc02f01350276017809c813f00bc04f41278082049a092c0410249048e0208122821b00c408640ad807e02b2057c03f015d09460218250822300c408842538086094a087c031021d042e018810a88130114204440b808a102a307c5ed0c1d1fce43b87f2901321dc404483590ee20e23c4c8810f110f7644083dc8e6f220439b47ed9102210a006c85b00191e5e42d87968e8b216c3a247b190b61ec23a8c85b0ea11fae42d87ec8e4f21ac393479590d61e523b3c86b0ecd1d6e435875a8fbf21ac3f547c58fbe1f123ddc7df0f751e7e3ef879e8ef71f7c3bd4817906a205a407c835101d1fe641a87f88ef320d43bc483b90ba2152115c85d04551cf6436873c8f6f21b43db480b90da202a3f2c86d10751f763ee87e48fdf1f743f748299052213a3d9c8290f651e46414879090af20a444147e390e21f8a392c86f0e491e4e43787928d5321a435447e190ce1aa23c5c8650d511e2642f86a88c7f216431f478790ae18fa1eec7e107b908ae3c5822a8e7b1e2411547378f0e08aa02bc73d00ad1cd639b80568e531cd402b400d8e520032393c72700190d3637c834c86ab1be41aa434f8df20d3a1a9c6f906a51c3637a870c8aaf1bdc2ab455b8dee156a2a9c6f70aa5155637b85548ab31bdc2ac45ff8bd617fa300c5eb0c010f9602683e49e57013479550e18cde1e8a721c0491c8539b637e8e6c86331bec18c50db8df64b2a43ac6fd10e909d613a92a690671bec419509980724aa2846c04d2545417e37f92c4a0131bfc94f4f9384ea4a5a12cc04b04b10976025825c882b013420a4419809a1062209c04d082510460268410882f013420b471d8dfa1c7238dc6fd0e351c6637e87188e3f1bf438f425b8096096a122c03b0489159637f85648ac71bfc2b145698dfe15a22b0c6ff0ac1159e37f85668e271bec38942358bee08d205cc047017102f602380bc8c3717cc30d412f809204ba098c049026104d602481348267012409940bb808e02ea05ac047016902de02380b6814b00dc052411d80720472096c049025918662f986188c2f17cc30b42438076090a125c03b0495091e01d8246849300ec12443f9807a0fe21fec03d07f90fee01e83fa87ff00f41ff47178df61c5a38ac6fb0e291c4637d87108e1f1bec3874f238dea3c8a78dc6f51e35218e01d88629f131bfc9704f8780964b327bec03d24913de61b18f629edf4b6431f4f6382ca49e492347258e4a00327aece8505853d6605a808d011e19727a8c4150bea0f9c35f4f4f8d7e040479e4f49898a131c0154f419e8244cc2ef91349e8317942f192089e7b19543298095258d3ce679c9129078a447279cc3c7079246ca799c1b1035602140524f2f86621f4411e91750c164582795c48907cb0f942094f278d5a1ba2791c6f70df234f278ec665047a0a7278dc6f71c1d3c5e33f85f30c4a4baa495c92b009a14ba786c5f70caa091c1544f058bd617b47084f01878e449275ec4470946120a73ec6d10a861bb273ad23f231217ec9164e5b8a56394635786ec928f1b4429d86ec927345242fd910a88ab008c22a8e50925714bc29583e7082502ce22a80b3012923a60a981510dd9232635888878dd21bac0af8348910b1b4425e86be90c7017c00d82469093402484681c921b5211e87090950392))) (q (q (ReplayFast.packedGroup 6 0x91a044c11d05f20c1c35f4087810e022432e548d8a424e3aa45c43f02a614842a2548988f602baa43c1c9056a02b2a42c1c927494f6601893d8a90707e496254818cde1a429c7c153271d1f8e01b80db00ed0fd620e83db08120fd43f187e8a8ff1a1438f485b86b20e1c42d43fd8b5a3bda1f1c3e307f9391ea3f8e470af615f46cd547f8ae2391aa3ec5a90ac151ee06e8089014951e607382e9021151de0358073095951d60a98521025d51ce07b8e42a4db01bc9365471897614ec36884faa8df0204056546d8ce21ab41bf8710a8d7022c96354698caa0aaaa33d467155a08546815467a8ce0e1410a8a98a8cf32cc1c98ab89d0339ec7758f4305d63a02a32ce77028a3b5aa31c2e702860422a2cc13901ca048a7c7c101258d1096a2c8f81084a3e3aa30c2eb04513a2e0a481411d15517e3ae810aa8bb035404180b4a8b70324741c07d013539a606980c51cd139eea2d8e8305ca39eaa2dc2e705d23bb2a2cc42d08523dd29e0c7592781515e181942e9c9f010c01f8e4ea8ab020c05c5437886a50daa29c769024951466238c4d07e6310aa27c74b015950be2fb942ea89b499c3da475380860ad43a9544b891e104aa24c0cf22c950e635c85f30bea14b4295848d0825126e058849a9f173e2ca1c54478c7a1562a22c5f7288709f4123525b8cc60fcc92d54419d9e135c76b543f892202daa1ece770bc63a2aa1dc58d096a1552786c06300da037478654399daa177c76b54378be617d428f841480af0ad402b4f8b8bc617947c54e958dba0e2c12a824f1d2950d621c83f8a86709fc346543181ba12b258cc6ad08822c62a17c27b048d3c8636585fb05dd3b0e7908ec3078a3afa790c3c707923c82a16c27f069150ae356870ea853209c97b834ea84f05dc0ba802aa84b009c09854238eb20422a10c27704b142660a69098a31b0aec8c6541f8d8e1b0c5d151c181be0f527e4cfc922fe0a5c8e0541d81ae4b12a0dd27500ee18ac378541987e64ffaa0bc27b049550560128246a82719ec312868aa6af07f42dd47718ea21dc23ddd2410aee4d5a34ac23d0f751a4e34a86410d2521ae2f6886aa8231b3c86d540f829e04baa06c2d50dbe1e22a05c6730e3550260a88132a80f130c294540581960b2c04d927d0f590c5616f80f30629500e23584a10d151eee68082d50f75500648f8822a7ff17f423593fd8ff220fa92ec3ff087a49729fdc27d04954fe621e83fea7ef12fc24e86e8a7eb1a7434b869b0d824c7497c832b0a2a0cbc29986ec902b101c40a53f3850a0d329f8c45707f14fbe0ae93ed81be089a9f5c2df02260c429f4c4bd0b064cc29f3c255049e21343e2832ca7cb03e47214b75a7ca2dbc2b88b74a7cb15b42bd8b8481f718ac016807681f303e407d93e38dc21afa9f0c1310fdf03ec07c86be8eab1fbc3aa410d81ca04329efc109066e4f763e6875ea7b710741ed810b0ec20fd29ecd3b90e694f5e34486870cb94f56181811c893b10f41fc4497892e127202bc0570f660b323eec3870716328a3a4c3f50fba1d229e9c123001209429e8c6d10dd54f3e25e8583279b05cc2b153cb886e105a3b0c7dd0ec14f262118738a78f191c32d82a6a78b1b5c38b53c3a5e61e2a9d7c0d5275d1d6e3ad874e81fb03f435f479181ca042a185c22f048d015613e802501e60c2c123405380a6014402a823f0f221d7c3a393c18212000c04d53bf878a0cea9dec0e702154eee42c876527731d64085474da4fa1d329dbcd590afa36329dac109274204923b7c0eb02da04943b3876ea76701f404d816d0eda1cfa05bc08301aa02da71cc4530b5215a2206cf491c7214a4095840ca76309ec1224d0185aa0cc41774853807a214a5a7cc4f169e0d7c6804b1b987e0d6c58d4b3d86ca0d6459e53af810602929d6c4c30a554eae6ba8d3306ba37fa9d4c4b50962379a9d3c6c310ed4e9604080ae9053056c113462380ae20a43114e399e9214aa596c6bd0a552c2e2188e38845308a411f485f965a217c1ae836716154e8e06b80baa7431d643b2539f8392401a9cec7b705e14e6e3bd8804a7330b549a653598d8a4d6294bc6c5252d4db6331936ca72f1d143ae539585ae0d641a75393889211c240dc73b103614e29c8c6cf0dd14e3e07b812ea71b0b54195538b850e491a9c4c39b0e354e1e3388710a70b177c23553038a664c0a207c683081e185a9c1c23d0d9617fa9c0c36110b54dfe338937d8d9e1c429bdc6cf0dd94de636b83730e214dde1ca828710cd4dd6319870ca6e705941a95371847a0bba9b7c4b30aa94db61f98600a6d7113433c8486a6d3048410a81dca6cf1124972445188a219729b2c0ab088e0b0c9b1c7310c7d4d863d7935f8f920cea9aec6390aa54d3e3638669269d45864a3853b0f9e45829adc08300554d66333870ca6af199c94e53558da60cfc3765353829a04b29a8c24f057d4bd636e824f04aa4bd4194534f86d61c329a6c5ed0dba4c7a3e7c0690f9d398e33c8e628db31b6408d84faa69749cc9558514a6930a141b192ec858302ac33c82c0a17706d40dc90baa5b74b6c10b534785b24b7a9a2c0ab0cf23af29a1d2dd0a294b4e09086df09624b4a96bc12125ad497e369925ea683196c155533f82421b7c29a92d6a67b048436f92d689071134055867909054cee16c834ea67349e41a7533782a6) (ReplayFast.packedGroup 6 0xb6437b81652a365474a2352aba5564b5aad5c66f0d194ba6974834cab530d8c9a492e9a5d21c32ad3c7b705dd56962f6867725714d961cb85ed26c9568e0248047040d4e769ce8878ab430ddc388473d84f6537439e559f849e1f4c98e8328a6bb21e4439931f25aa4d729bad2550e564dd41a6531190724c4412a559d888212b29b2c24f26c9566e33f8690a88f511c1aa550b8df20a14223950aab3309e412d551b87260b640b2951aab2f19943c355959d3a3c72ac9c2d705e5564611e9383107a0bcaa26c2d7050a08f41a9944d05e54f161be93c4ab1f20842a9558d8cda1b5aac5d267106d1b5e36b837d0e21562640086910942120aac3c679088e2142ac2c23d1dcd55f60b28575248e1f5c97b882510fe55f2a98c44d2a61560e38d871d2b031a142db557f86ea0f52abec70d0c62536aabdd259030a495aabcc651055555de33782a8aaeb19bc15553938bda4e4aab9d279201155c69339372a71706ac0d8808502f940261ca938a8e2b161438a467182e640221bdc6d70ce20dec388556f8b4621d2ab6c66d0e1d40262d2900885f70bec35f556b8ac206442b4535185060b149a85569a4ce4fca097c14d025d559e33183f3089219f433688750b161e84411891f0f52440430e9402a59f093c9675565841e082c04580b8aac710dc29755618b4e3bdaaafc5b10e3955763568710aab7168c38c55598eea4dbaaabd037217a06f48a044ff889a05941c4859d09fd555621c83feaaa7040c0b181aaa5174a2c092555182ba089aaa5c56d2a95553e3408616aa9b10ec1ff526ba4d6532aa79c28506b60e24a79554b8b1e45d2965c4b3259555262239520aa8f016c015554582ae0472aa1c87b07e61ea423555418afe15d46da553f8ca61afaa97c2d90d8a54baa9ec2df0d7d4b0625892c0aa5f12c4a9745078a0e4c7aa9dd527236954e62ba936ea9b715d4a6d553787e6532aa9ac447107554ce0e49046aa6319e441d552f8dbe21daa96c04b009a186a3cbc65b0551094612887970ed1545e2599516aa4f549c8e3552b87560f0c8a0550582ca5412960c5ed25814e563ba93949dc3009c0148ee0aa53493c3004e798df20b6476086df1cf1549e1d69124aa4b135c8aa552389b61f8640787e0aa4317b433a883aaa3f130c35f53938cea21427e1c57327253f067e184631f8153f6a7794fcaa3b1f4c2ac8639263d4b0636d931e8c1f0afc960860e846b0b7411a551b8df22084413931f25ee18ec1aa54fd8ae653f2a8cc16509fd545e2268558846b0a3411a55158bd64b32a79c4b302ca15cc22494f3248d543ea878aab070e29c2a89c0fd02f95446555835b14b5543e1c4838f17913f168f584651f8954362238470aa1719ac41d5509a126075c8065507a01e42540eb915aaa0b12cc2ce844d0ab5540e2ce87a0aa0307147ef54ff8bda1b7412794e6a9fb12cc2248558a9f71e2441b54f9a06644dc0de90b4a9ef208c3d054f582b20472a6dc4b30ab153468ec906109ae473aa44c7a50f8104be077812ea90f198436185fe89931324a1385630aca132c22c802a8993132422b8560846b090411a547d86ca0b141418f1ca55311242bb92a8a8f305cc2b453f385ae0d7c9f953658cf24d9207dc62901f510362d7840ca7ef081405d4539828a14e2044c1570111138e27193f6a7bf050c9ef4f51809a3d42440c449110151a60409486a7cf1b749f35461887212b28b5c4b322d54b2e36492ca8e2b19b438a54558872536a987c049261d50ce0a19478a68b031ca44426184c2518239ec66f286517be2cb934487bb17bc1ee45f18be21cf2115c5f104551cde2f88736860f09ec183544f88a651f2114c26104513c363218f0ca7ab190ca3452eb82ae4f52435c67510d5216609c885890731be441c47ab818a0b3ca2787aa81ab0354a2a4f2b88624baa322c4331e550c663228318a11b10c48464f9380763e4a16fc2df29a153ce3eb88250ab1120e2ce84828e2b0dfc38a54f18436086403b54ef8eea0d4aa76c37721b553ae161863d090d53a61fc80230149539e20287bd06515396219848d082d538e020813f0e7107ee06c849103f64a02a70c4912491537e0db946ea9bb190432882a6a9b700f406e807729b300741fc54d78f621e0aa6ac0d90171534e06e80a48123024c048865ca9a30b740154275845a09d270ec4911c39533e33384490aee11aa987c14f261d533616c832d260a0d32a65c44708d553262fa85f30d7214a4a63c433082553161bb88328e271b3c38954c38c4a1bc2a60c4c30b461582a5fc6af0dd152f60b6876d0ead1e4609c8790a97749f4a5454b980f6030404e54b788521ceaa5ac43500ed52260409488a96707a405a543f840250faa58c10927bb4f7419d40ff85d20cea07ec0ff01f91f8e221815d0fc552be16f9294a77310f41fd4819886e105229cc53927722062a56c3df08620feaa55c43b0a8952a603e809ca8ff16b4a3f54a784fe01daa52c583294712f42b354a181ae527e24880ba8ed71f343b5549d84ee0d22a4dc7ef025d526621a8410a92f03bc0985495897a158a456c8af115a01da9e4c0452791524e008801900ed523611782e0860b003c00b807685ef0c1417b86bea78307dca464749a4fa4f02005c00b000611a43a4809ca8eb1fbca3a5491887e523e06f84ac87c30f841fc430785ee)) (q (ReplayFast.packedGroup 6 0x1a2c30e881512ee49ac4b848158cea14cc29d858112f225ec25a8814ac87101c202552d8d0254b2b20c67f0c8e122c3454495886a10fc24a563f8c4a185a6a4c6691a91205e25a884510964b2440b91730baa144ab1ec049009a14c2b1dc255080958e62c58ef6aa37013426186ff0d7e546c2fa92c700d2104a4d1c9a3134a01da9a9c0ef26a552d602694b4a58719e416c83850dbe093c95e8845109a495439887c51db24b0c95f5637850a343aaf5c5792bd5548e36485792a45522696f948905851d06226884f0e824af2399c85b0e6651f2b1ac33129cd0afe33b82beac67093c143872ca68f0e4c9a35631836e40e259dc4bd0b062ceab17c685093d58b62198414ac570b5c36392e8ac530484a6652bd8db64af2acfd2671db154f636986ff0ca61164a9e553f8dfe54fc2b453178dba567a904c4b3262d1a662ce85568c631a8c34c869f0d4a21da239c287241111b6239863108d9589e43d9625923e4e0aacbc6630d8615dc3864e858bd61be41429596857f0e4476c824f1d0a0afab11c27d048958868169131037a42b295ec6752579587e042802aaa3f1bfca8f561d82e6159ab06c6d3007600e41894d0f8bd6343aa75d29104b54cfe33c80ab0b2e53aa2adc4b502ca156a75ec3950b2e4cfc10a960e8f4f17ac33187a71d794cfe1ca8165089a583c99f87d51046583299fc213015619e42268395050e1be43d28801267e0b04161848304c61294a24560f82ca11340ef877325924954b06c55b0d4e3d62aa9c36316a154e65838b2b04aa2e42a98c43708254cfe2f5933ea4d7198c880857924d5540e2cb8dd0a71b0a7c065829ca687247c880533f8cca398a935d3fd2bad48261ca8350a37f575c8cfd5870fe140ce2ce88609d3346fc81982b5233d3526141924c9a8f54e4aa984dc9a830a1ca98486190c215d494e4d0f87e6198c2bc8d0e9a3b12c468e4d3b89660fcc2b984de9a6719bca6e86909a533a648bc4d1d8a6a136a687c4a324d533fe2c8933e993f12c429a86f905b2048436f934290232044a814c3d85b24d325e3c57f220224343864aa988a615a24c1c17f07b12046921848290131b4437645159a864b2c6884405ac3a351c202872119fd10164c18d292c3a351c36286f52c1e2aa42bd938d193e2f1c69984b10a6a048436f85151022202439584dd020635042f58661080a583438682d3187a0d5c92f4bc7ac3a351c6a48875178e4e344c18d292c1e2aa41fe85a31a3a34ec33c80ab2412128c687561dac021614b0e52e78946111c973561d9a1e15ac9c689831a5234ec6a093858f42208c3d4844907e6198c9c292caac171e84a00936ca71b583c55485970b2a3474b058d32a5af10d420a4b3b88a6169c2b04983930633fc39095b91a8d260e4c18d3b2566351c6878bc71a92199c2be86f5130634ecb078aa910ea169c68e8d410bde111c33c85eb0d861ff440187870fe61cac140828324ca1c3459d809706ae55d24c2c4f5032e13ea4c1cd49130633fc3908d470cda260c67f872125f6351a4c1ce6d07061b4468784490ade583c55485910dee260c4c294c51a8e2f1c64f866725ae34cc29d9355128e0ff43e78c3d065e0d1c1e58d1d1a82506c36382d50bde19e42f595a70ffa493459d8281262b19bc98a52d7ac1e2aa492086df0242208498e92f925ae14cc9aa86ed187a0cbc9c655138a7616da048c0912a25586e07d86eaac334e5c3c854a78882529ab07d60f1a763524b09c5ab10e9583eb0e96132c1e34ccb0d85352c3158763369612ac37343cb078d332c2616346a092cb2c334bec69456178b663bdab0ad26d26b9584eb098d489c7305cc71c56139a8e1c8467f9611873239b2a76c6cf29d9583e42a8d48ac1b0b543668404ac170ff46a456098b621c62b03c66d1a21121e4008486a7a71d9c3ca93d2ac0b01ec0565603876a0f248e456018cda57fe367870eabfb1b9428e86beabf7178c910469586ca1a52713ce2704a957e61278d8aa59b1bdc93984b52599569e9a7836b047a569c43c5173896a16648b9544f897a513aafbc3e9020613f2950d2a1022120ce1be8832abeb03949ec55f3889220eaaf8c36106ba3142a50c1f1294151a60629468a6db1b249b651018d9244029c1c665270557be3369378860f08bc18355ed889215bc2374ec98cca4e0c11e8ec8abd7198caeb559f85b2567c76c52b7850e4adc76c55e9872629caaf3c5ef2bcb200c3eb55e3a5ee3b029aec43f095918b6259857526ba1c343168631263e208492555a98cd256a2af0c35f1725577e1cd871cabbb558425655db8cfa5202aecc57b1aad575e1f995d6a4d7111c93555d78946532aaeac5791b81553e1c88ba68f4f111c7b744858d021864aa7824d08020b0c24288030f4d574e39882c2aba31fbc09655cf8732557aa23c393288d3b6616c8ed8a76b03949da55cd850e0d32ae5c5850ce10f7e1ef83f8ab9302c407055c78cfe1262ae2c0c925b5570e2b8857d16b1535e06782d129ae085a228c67f08a1570602180410659510e1169442aa6b199ca9a443b887613f2adfc3e909f956f6846852cab77160c338476f8a021dbaadcc66d25f5542ea8587d4ab6f0a1c57f55b58c8e193c34655b381e253d29e1c5ed27860952a91c5eb07e6548aad8c0ab26d556be14392e8ab5b0a1ca8ec66125d1546e2f9951ea88f) (ReplayFast.packedGroup 6 0x20d43958e9f1a9651b49bc8b3f2706310274fc6c30cc259b2110c993099e190c356871107b2087c110961a94833a6c1908f06910b221414382d90be617dc12e966106ae57343ea92f304aa384c5208e170d86198497481791e160f342ee8eb89483190ca3693792cfd05e62f98a411c26290c26786ad0dda0a1c16c86530d7217dc2fa86c30cc24ba42b5965f0ac23e240bc93c1074a3a7c1908f46acbf17ccb2f5661899e5982b3fc5f31c262e44b488c8cacc30f641e9965b843a0e92b2bc21d07b1221626786ad110957e61c895a1880a093c5e544cf899e599aaa7c5e31eed54e60398075069153ee2fa9434a88310a42178f76a84317cc2fb9420a83f17cc2fa84150b42104a9dcce2f1c6e135c70f539d92d2290c1278914a563510473b4f95833a1c3a72ece5d17b53dae36496849ebf595c79b4f13aa9e3102765ccf1185a0d846514e5dabf232ca70cc3c91d9d23a60a89493256117a62f18f94899f1b9c13f86430d5a23a4267833f068e511470c84411e2617a49ce8f6b1e52178c15a8ecb1ebe39722f4cc1112262454b4a807701be17a29cec3470dce190c35682bb05663bec7298f5f87a2037c023871101f53c4e2f9833f288a1b9c2fb827f04b2195432186ad1dd23b941e88711054e5a1c7834efbacfe3afa267c4cf1de33b8c3ee8d03072232ca771cbb717b60e145e544cf84fe1b9c2678ee3069223a47b585e31df63b2a474c8e907393b8e35c85f50d5a01cc0ab83f909f523a637386550c860cfc1e583cf288a0a9c789833f288a0f3c1a386e70be617dc13f8259273a3e2c77485e90882093c60889132d29133e37384cf11d23d7c5fe8ef1068e0f3c7718f8a91d3133c2fa93b90dce33ac4b4896519ae4e741d188e919be14d47bb83f319854e7667586e70caa190c19f83cb079e511461682a70bd208f45954f5f899e1b9c2f985f704fe096432a86431de20cfc1e583cf288a0a9c789824f1dd13c4e2f98e13191a2e4411e85e89de30e7426748e98dce190c4748f8b088250e40a8820320361e8ca6448e98d7207cc0f5852a899f23a41a184cf0dce17cc2fb827f04b218743218ef11df63e2c77484411e2633ac4b4896519ae01dc3d18ccf24d6330a789c5f3049e362c1c58f2907923b2a77dc3430c96190c34880df0dae03ec4e48ef98e422922778c8e906862ff4b398ee3922a244c608827f0c3a190c22080770f462fcc9358bea91d3133c37385f30bee09fc12c861d0d5a0d2403988e902b6055c7c5943d28723ba477c8ef117b62ff47718c049df31b9ca1e861d19ae32cc66f8ee39dc614d41e4939c9de317cc1278d8b1be238041c585351ed53ba678985e31d71386619f94450dce195432186ad1f160f4438882a71c325a1c77c85df1df538667b085df1ebd133e32186ad2b42133a2f4cefb0bc63ad2267c347067e1b9c2f985f704fe0964b3994450bea4ee430e85e90be654e470c8ee91dea3b9477d8ef10566305c6088c15174e2edc5fe941f290e1b7416a84cf29f554e6321802d0c5217d49dc965b2a722924647941b1e1a5982b2dcded142231cca0d823d1e1a2ddaa9cc6f50c3a17cc362857b2a72384c6448c1119d6093c36e82d51e1e3c4c26793c2aa73190c01686292a7225a4616941b047a3c3459555398c52190c01696950be654e4646824f2cb63c3aa9cc6610942187432185f3047a5a24a9c968f108a1e8c3f98b6b2a6e2d82b44d44506ea5a22b4acba7122a08f4a0d8f0d160d5a4e3cf829ead234e0cac593f2ad035a04b3e568f91ca239c80d568d9c5e119c7ba568b9d7e0a547635687963a59846474b1dad0e2c72b44c6550c860a9ab43c36b06c63102b42c661178d5a0e11e8944ad030f24b3fc5e31e6d59f67128ebf052e3ad2aa3c5f70bea018caa34e8f856a3ae2724ce8f1c9206f4755567b84f20962b3ccb931a960d6c6c6567780da01c4113564f829e593ab3ac3e909f559ce32586430d211a662268698ace31ab4376566f86de0f62b36c5dd0e1959ae2f985f50a461052b34c57b0afa368ab33c64b0c861a32b32c19302fe3cf2b31c6db25994fae35d960d0caa190c2fb86ad06e20c3c9f59623258e0284155555d8c865572b30ce15047a2e4a77ec5711df9597e2b88e0caca717dc2fa9652acbb0dbc122565b87e6317ab2cc2d706c20bbab2bce7f09ae3cb2b2ac6430d5a06640cd87169f0f09e47c35653a84e3e22b28c58d1c11593e0f58226ac9b4fac05092c6a8d703dca35564b8d5a1baa771c5f51dc61b9c9dc9440ac9359242f285e3246959268aa85df22a1591e32486510d1959160648141042d3536224844d1a994bfe21f92feac5f442c89282971f5d4e761da91c4a6c74e7438652ab8a761ba280ec8650c9a21aa80dc6290c5601da4bcc9791325224e47980ab112525e623b887492ef130cb1e481588a658ba23bd01b12f614cc23b897312ee262c4b884490ae2162c02589811326205429d8e310b6625e420288931292213c36d92aaa03711dc4b985a7132525de4c0866d12e24bec40ac47712e6162c02e80610a6615144bb85a1259625ea23bc47500c2016c2568981102a262c33086f50bd6013402580471c62101433a89930cfa39b41c1872112da5844a408949112623cc45f80ab049e0a0c80e901b058611dc9b148159302264c367952d080a162c336956d0cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec730409f9e5a3d4c76780cf02820984b3984a1059a49f401886550c860f245c8856b031e06445a68e2f05563c7c5a5809f01361d24365844b1d37198c9ff4b918bba3dea5a6cf2d04e2033c74d86550c8617cc0c781911c5e3d5c1558f1f077a2e445a647ad88ea10223b3cf2d04e23d4c76780cf02823a6c01887670e723b8c3d64f8f81ba03647178e611e3e01ec04d4f6785520e027adc0cf1e3e3d5604d807b290639827a9cf2d04c259cc166927d0206194c35c86430d5a060c0c081851eae38bc7bd84fd0e2e0a64065809b00f639840fd85611c8d23a60c18ece84c30b3493e8eb104c238bc79680cb1e3e3a0a130ceb101ce3a6c166875904c23b3c0a0810905c650bc77a88e91ea609a479648e9ace617cc2fa841b00a223a43738f811dc6108c75087ad1ee61da4209875108ea123ca428e6091d3037401b8f77288223a42108f8102a23dcc13f92889d37010c7aa42619e5a098474d80e7059a1d6408482e305d650bc77a426182b659cc06e8037059a1e340a281391eee3a8421f928f261e3c3c13d8ef503323d5c14a82609ea73cb476781411d6200c406787390e9e3d4c73094df056a3d56a108f0e9ea700c47678141019e3ac401b967302061ae435d85f70bea011c041802b020250fc7bf81bb1e8f0f2496d4f1f8bee0a4c14b93b11de93c0ea71874e9c335a343b2c1911ef50b36a108f0f059a3a8409c8f1f0062010c3b287ad0e6a386471780cb1e593a4e0698f2c9c3300dc78782cd1d4204e478f803100861d943d6873502061ae435d8f2d019e03147678e61008e020c0c08f8e8f5b3a842f985f508361eb447486e71f02108c7b98413082a123424785011efe39840eb885891d3106c35d86b30be61ab47bb842128723a4a3d6cf531ee90b367968f471ed20b3405f80cb019e03147178ecf1cc2020c0f580b4859b3c3c1318f551e8e3da40a880430f5a00c470c82cd0e6a050476781eb1e050b360a8804908363b8c7c0827f0dce23a403b81eb007600dc1669681059d386678782631eaa1eb4031806d00de59cc167930f1c313d567a38f6902a23c3c02180311e5a098c15a8e6103fe04b400f80b5017e035c06c8ecf1eea050439a8f53885610943738f769e8f192c1c18f438e3605e20f4c1e9044d3c7e1318f2c9e070f3c1134eeb8086099c39a4ee3883651042118e9facd63dca74dc1991ead3a4e7a88f72999f05c4963471f8e3e05e25d3c5f30bee0aec12e8f0e97232d2c30f9164933b030c0678e528efb00e4b3244cf936a4e0c46043cd8d5a508474f436f9d3606d40db8e4482f317dc1b783cd0492333c0bc85f304ba133c772899d07221df478944cf8bee0dbc1e68249199e05e4267831b1dd62e442f98ccf2bf205e24cec5f30bee09741b783cd0492333c0bc8ee51e262e9c11e8b3e879b05e41b783cd199e133c4ce85f30bee0974b448f1e933b192c321899c974f4c4c6a24b918efa2e9a1e6c1791dc6333c5c8817886df333c0bc836f079a2e461c8838b1a050f361b78ee302f10dbe2fb864b0c863d0c1e6836f17210f362f985f704ba05e46678f0306360c74749804907993c0e32586430d1a17cc2fb825d099e3c0c9ce93ea9e87133c35d86ad06e20c3a794c38d070a2ab278fcf5306363c7a667c1790706133c3258643199e32cc1eb8691099e1ab4376815d0dd625944b480df2035333e5db87dd02f3133c32186ad02f2333c6598f291d863d0c7ca81791e8e33c27a1cf43078a3c92794c179199e32cc32186ad06ae1c447948cf09e8f05e4667872119653ca61ae8ca2999f05e467584cf0d5a1bac30e8f29199e51b41b98b2b185a5a446514ccf82f23ca41ab8cc30d5a133c37589690c8633ac67886c30cc218742f98cef178e335c4a38e7d19be03ec80e87a3199d3ca635684cf0dd61bb44b486430e220f640ae8f0b8c96190c34880df01f53a7e7c386ea9d373a440e48e4a906b00e42fb85f5011603c4015422182ca16442b8933882f3088441a837502f139ee14292e882f320d40bc8b0718220884325864306e22f2c5d3899d2d21396693388829723588c3464a41a036599a41ac17917b6133c1ce8f47078a3ca23becc11047a2c1a110c179044220d47aa84cf1e86290435d86ad1cf63a6c74f8b912c1a0c449a980ef036607ac0ff92c71d8e396403c814701861df40564b9197222e9a75cc14326bd3a7e2678f43074e0e7c0f583c71d8d39ee2678f430be617dc35683211e0e096472ec2790dd52e462f985f7172209747834b91899e3d0c19a833105c617dc1908e9b1cba2e44038814d048e39ea72ec2e3099e3d0c2fb86ad01de39eca2282471ece01d43058f5b2cd61bba5c8c12d036607d40f581ff1d5e3b1c72c80c328de1df63a5877d042d2906024804b148120d641a81792aba305c5d383611795221658e8d4b2bc2323a41ac179122a0f3626786ad0d760c3c2fb83cd2c46133cb2543cd899e195432182ab0d765834356964c844317cc60a81798be617dc12e8221073a3c2c72e824f2b4205e47aa835d06b6385ca368b9082f317cc2fb825d04420e74785824f099e3d1c72e8331191a0d5c0bc837d1c2d05e62f985f704ba08841ce8f0b049e05e4ad04221910a17cc2fb825d2b423c2c1d285f30bee0974ad0822106ae0f3475c85f3099e10146a286430d5a1bac30e8255108a) (ReplayFast.packedGroup 6 0x14b204fc2cd1d9e002404f85211d4205ac5c842cd8012027c2908ea102d63dec0008e870ca61ae40bf85670a760a8e32186ad05990636321811d278a391a004c00900023a1c0c6812f1d4205ac7bd8f7705463e240bf81278bae3b3a004c0011d0e06340978ea102d600e417396531f1206240c3817f1eae38bc7678009024e4f5444442e7813e50dc7b983cd1e1e0004743818d025e3a840b58f7b0c8617cc356831105ce011c730870f066e182c7c086e71e960c847338f2c866f28942b88a3e8623190c356870f1c8d0b9e0008e87022a0004743818d025e3a840b58f7b013e17742ec8ecf1eea52843be42a380023a1c0c6812f1d4205ac7bd86b90c861ab427a82a31d9e0b360ca87171c8d0a8e0008e87031a04bc750816b05463dda0b5c0011d0e062c0b542cb80023a1c01c85f70bea594ca13816b832e3ac4767812702d506360008e87031a08a60a69496831b3a84114818d1d610a8e2eb8f7a8453027c0008e87007203c402b817103fa4b1c7308f6900963c3c5d3832511dd06360c6809f00023a1c01c86b90c861ab40b18229032e064c0ca81f103e63dec7ab87171ed2391c1a58115130a11dc79e423f808e4d6a114cecf03662e440b5c13b01d6000474381a303423d5c717807d01920024a2d87430e7e49f43c7876d0efe05ac10b835907720f347a58f0f28ae08a477a418d83660004743854702e63ac47c480eb0346065c0d08f571d9e38bc06480092765049e0008e87036a06f475880571cc103fe321942a813f3dfc04f8f7b00023a1c32186ad024e03fc38b41278ca6027c0c68e2f1efe3dec0938eb10a961ae42b080011d0e17dc723811b047e092477a85c51d9e06547ab829b2b862e1211fc09f00023a1c7bd818d1efe4f5407fc19501fd06367bf809f1ef60004743819301fd049e0008e87013e3dec7bf817f01ff1714767409f9efe000474381970ba23b3a02bc0471069014e2f985f52c59002614c8f2c8003000404f818d1e9500060298f75013e3d2c0a180011d42039402b8e2f01fe0424749800881ff027c7a585f705c60ba41738ef51eae0a8c124405780023a84072804100a63dd404f8f4b028600c42fb80cd0012042417182e91dea51141248f2d084a0a4c1e29164801303940208f75013e3d2c0a180310be617d43ab875d0ec61cec20d8425083e3dcc20a8501024e0c847c38f0e8003014c7ba809f1e96050c018804901fe0b2c3ae82cd0002398401f873524fa1e3402b8ef505d250cc0848eb101c6002411f83111c5e52e414d968d0eca3d5a188c5f70bea00dcb0f405780a63dd4166803101fe027c7a581430002398401f873524fa0b2c3ae804902061aec2fb85f50d5a00ec02b82e30622042407180e700563ac40428e2f1c3252e202bc09f1e5a00fc7a58143006217dc18b82491e1e0a4c02b400180a63dd416682cb0eba03fc024809f1e96050c01885f71e5a000477a803b28d63ac4073810905c60b9c18b944504923d5c7878f8105260a8c7758e2f24fa0982000c2cb0eba3cb40298f75059a03fc024809f1e96050c01882e9286604247588001001251ac39a80370f1a38bc14b823e859b02fc06380cd01a239847178ecf010652ca165c0531eea3a4c0298f7501fe027c7a5814300621ab439d80451ee60b2c21a84370ddd0b2e01880531eea03fc04f8f4b02861cec01f8e61008a3dcc2f985f5082659ac2498f770b8e3dfa07fc41b0856107c74f8f7680a7027c7968f4b078a014c75880e7013e3d2c07f82e3031a050ca5840ff9e5a014c75880e7013e3d2c0a180ff02121d7c3e6818d013e3d2c0a193be84c301f4065809a81ff014c758809f1e9606340a1810300621ae435d86b30be617dc2fa86ad05d20b9c77a8f570076091ca22886304920c5c1518f2d00ea3e041498f0f1c5e032c0218e830e861ce49e48ee31ee6512c7a74053813e3d2c0298ecf01fe0b9c0c18f5681ff014c767809f02061ae435d85f70bea1ab407f8e2f05963bd418982611eae4f5414d88b9116a0614a138f7b09fa2c5c5898573161d0b2e0298ecf01fe195432185f7059609240c182aa8597027c35d81030d5a0c44130c05311d103fe02981811d9d014e02980cf1e59014e04f8f4b078e027c7a5818d028617dc07f821708963da402982e305d20b9c77a8f57048e0924151806d052638bc7aa87430e8e1ecc130418d84de3cb2029c09f1e96050c07f821708963da40d982cd0e861f6c3d782cb013e040c35d86ad06263bd47a581430d723cb419b80531c5e063c0c68f7b09fa3d5c14a836d0af62c4a029c031052e026c3a488b7000a014c39a43378caa190c154818d054d0b2e2fb8f2d066e092418b82931e1a3c3c16582b5258a398219bc09f02063d2c0a180310d7617dc35683110ece0cdc9ef87cb0002000c072873b031a3a847718e2f1f02026c14996228ecf17cc2fb927f1e1e0c8475080f7025a01c4b2e839a859b027c75c8f4a81ff027c7a581430f021e0c3e487b101fe3bd4796826f04c20b8c19d4261813e3d2c796826f028600c42f985f70bea51141248317048e3e041498f0f00ea4f241658f73056a104c2478e6081ff1e043e4814304d603fa04fc2cd24fa59cc1308f2d1ea63b3c0a0809f169a1e043b38f810dce553a5a6c3a7019e3e3c10b844b1ed23d6c717818f1721112e0e381c31efe)) (q (ReplayFast.packedGroup 6 0x19bc30895cd25d2499c2bf88c5133a56144eb4611807200ec1ab86111d8926767688928918b19bc46249399c6228ba474c2d50efd236e2ba86c50cce4a743d048b787e615fc3f348538c4a221a41ac2d925d11f9e9a7890d24a11f6e36187ba8cb300e401e865886e700e401d83728f93093471847b38c4a1ba23d7d2c924dd1eb671888da8f1f0fcc11e91848f1b010494947839e42494238fc0e70a711b5625e8039007a1b5438f437386e618423bfc5eb26411df625a92dd26791dbe14c91708e3f160427e47178cce4aa22a5c1d10392425a247d011039a3f6a218d0d9273e422a1fac19124ad0f7e0b282a2879b1874b4842a3a852155211fc12127e907ee8a4952520b5063649c915c82eb19a473d400980f603040049604822b17ac42887991e39034e0b9905e81a31b2492d40c7a7060d7caca40b787e6494204cc43107bd015e5ed83891795014e36e93c2809f198ca0c400f81061ae435d800f009e3a440c981810202034472280c51d2d014679d80c51ce1013e007804f030e020c0c9819f0d72194c0d085671d7e031472580d1022a044c0289457288a592a028c6430d5a1c5c76d8655054e3ad4b458b74809f003c01b8083009e014400080530302063c73b8edb01ca136408587570fce3afc06280d31c963b54023848f03f606347698edf016e0f6c28887ac80a7003c04186b90d76040406880531c96031475f40538d721aec0808053001e013c00083e90d5a05740cd965509fa026406380c500ae10fc2a2850100023ab479d8e7f01d6072426c93ba81331ae4329819b0ace00041f486ad09fa59540688e471ce1015e35c86530ace391c7c640538106014c75f8ed71cee031406980e51c963b542478ed30a160262029c00f0ca61ae435d819b030259542b3810101a2015c0298e6b0a1608fa029c501018e031479a8f3700a6142c798405782ea08fc06380c51e6a05dc02b423f9ca639941518e6882eb1ae4200852d00ae031472080e5013239aa068c0370bee17d411f409980a2000426b853880af1ae400083e90d5a13ec7af8f3b1bbe15c46ed400f8106013c00083e90d72195432186ad00ae032c007817502ee014c7988ebf1d2e3cdc285898501a2065c0ce8e7f1ebe0aac07293db01322db2068c00101a23cea0bbc6b902ee14b20bac0570196033479a400f80ae032c0668f3500ae032c06080bf02ea05747298047079a290400780b8879b000402b80cb0182394c2478f3107b63a5c0ba815d087e014435c8475092214c479f85450a22133420483f50fd211a43ac8f3b0f2213ac73f436d879a1c620bac0570196020c75f40d188d2134c6cc405780ae38cc0418e2501a205d4a1b81f11c36031c71a82a380a605de219943882eb03443c180831c4a192c38f40d180ae38cc0268e2101063894027800107d2194c35c85f30bea1ab40688039032e05fc71d85671c460a8c27a8115286e10d49638e3d082a01e42a581cd0edd034602b8e330be617d40688e3d02ea014c0bb841882eb1ae400083e90d5a015c71980d11c7a50dc27d93b91c3e05d47104177892638d40638e1a82eb140407280831c4a013c35d86430d5a1e443ab8763024a0db47118185030638ec38b8e4702ea05dc92c951a86db02fc0e48e1b092602ea068c0571c66388402886b90be617d42c580d10a5610d42098ef702f1034670f80e500020fa435d86b30be61ab47a88435277238dc284853880af388400086b908020f6c02b8e1f01ca1df42c585110a620db43bf878d1c36075c23f80d08f1b020ca0e8e248eff0db4288858b00020f6c35c86bb0d5a388ca9f81cd01a2163c56f436d8a22162c00083db0802020c712864b036603441b68e1b0e3f07bc38f477d8f1a38f40418e250efe386c0f880bf293d015e71080570f0602fc3be878d9c6a034c715405780ae38d40418e25032e176471d405780ae1e0e70d877f818a38aa02bc0831c4a00041ed84011c4202fc35c86bb0d5a015c71180eb0efe034423a87831c7a14c4a9f819700020fa435c86ad1c7652442a58e3709ea134c6ed4783808e00e435c81f1032e12b4b29843f0a5a16da3bfc0571c4606cc0e6949f1c791df62478e330a22142c71e8e3709224d72068c04f00a20342247c48f0e7f17cc2fa94c681a30344092425187b61022091c251024503463b487eb0811020e06780d10d721aec4ce873f1e6a011c0418037258e1df408f877f1e76063c0d081008eff033c39f899d01a23cd405f80830b8a3cfc24880b88efb3a5ca1f85d11e7d1d9e211873a8ecb52ec39a4477a84211da3a6c0e727b11d2613f88528e8f1b2cac8473f819e0324715470f829204ec7514477808a010c788416b82d63e12165c42301960b2a225cedb0baa3b5a215c27f25310c261849444884b098c14c82b528090f360f98e6c878f04e49da43b98c96190c373868c86db38cc23f8e3c831b05bc667400180020634a7d83378c96190c3474311879e1baa0f2c14f01ee079409642cb827257d20c6c5f5093905ae7c8850b1d49053625884de824f30cc63383631621027e9a9852c80131d3404d400180023a1c04f8f770012065c2f18ece80130004743812701de0534004809f05ce00e435c86ad1ef613d4b29818c824f3a8404f8f7702d63dec0008e8700120b9c16586ad0d7213d4151812685cf1ae4166c049009a) (ReplayFast.packedGroup 6 0x4e3414f80e7277a4f643ae841b0f621d14a5483ef07fe018c1bb8df308c20ae41674063a2f64fec901400b80c60d7c14282d71bda08f43658665141e37cc033934f00d25964179806504e6050c1a987d5123e1e74928938d053e10a400540698cca283c033934f06be0a1411e87b9123e1e74928829f08d2368a032c6651be6283c1af828505ae08f43658a0b2cb20bcc139814301ce042c3ae875f0f9a01943ea891f0f3a49449c694b680cb0d7c9f983af00ca0ce2033c35f050a0b5c11e86cb0cca21ec43c8873123e1e743db926724a20a749c6965905e60d4c214826f02861d32031c35f1bda08f433286cf19ae0b5c03140659db22ff2031c8832b3e2ff201dc6cb06be0a140638ec907565a4201cc15110861b4cae84037a5aa499c93b402d8022012448040138d8a15d494e94da80230044768803b002600e43618037138a39b443a802d132e0e6c2c5866f10aa16ac46089a9135e0d8c3dd403b802200dc768896a8073004476889b5006f1c84009c373148a004c4df961110ea0dcc00989bf148a0044736837106e6004c4df8011007200ec50d830c80270dcc4c480370076004c1ab835b055e2382009c06306e626244b0806700264a9c48782bf1c6228f2031c373121e0b14470866f005b0dcc01640158d8e0d84ad74011802a004449183730e4224f201ec383105500560088373002a243c51a89bf0d9600b433788e128fa08f41b2879b0f6e34044b040158022005401e8a0d13c6019c032806300d24c041b988b711ca19bc016403d8d8e0dcc7368875005a0e0c2c5865f0cde00f412b89b5120e27fc46b83670afe236c141870d143e21ecab085ab0f4a27bc97788a284af00f41b9802d0cde0b1c12b88fd116e22c2163c06500c6019c0348a2f1345095e1b9802d0cde197c43a858b0d8e018c034836704ae23345e388db0c3a234caee869284af0d9c363947d047a22dc3cd87b71a02254a01ec373005a1b1c4cb88c511f2275c1b3947d047a1e6c3db8d01129d005600883730da200544cb802d118a275c47c806709a218744434015807a00e4a3886d100220194009801500ce01a495383491c62105412b806700264a9c71886f500220dcc01688870cde187416389b51372230426785eb047a19dc1418460858f019c00992a7058e134449c8e9512b10b1e0338013254e22ec74a87ac84af019c00992a71c620dcc01d890711ea23b44858f2f005a19bc4584059a7e608f472c4011858e004412b803d007251c4368806700264a9c7188373005a0d5c32c805915be258451a8a3d13ba285c51382d50d960dea02cc06700264a9c718865f0d8e184402c890711e223b448588f911fe240c2f582d706f501661b98f2305061ad44ac895d00b2253a35ac2830d6a25bc4e983910ae258aa35ac28306e63c8c446845d0cee101435a8a22911b25fc50f86b5872215dcb15461180ce004c953866f11761eb446288d111a60b542f6837b8dba4b3212bc373005a19bc163801106ae0dec47088b11176095c46688bd05aa26721bdc06700264a9c7188373005a19bc3088a0712ea23f450189ff139a1bd41bd80588c23019c00992a71c620dcc01e803b0c2239b41c186b5121e258451a8a3d13ba08f412783f322cd1ad61b9802d0cde197c35a837b2c5615fc16b899d11f11ad64bf88b712dd18461b98913148a25944c782d50d6a2672005c00b27b10b1e4a1891906e624f401689352c22247433786c3111a24a416388b480230dcc01b803b055e00444a1893d116a24d449486c31232584448e888d058f15f4ad4401186e600dc01d82af00220b1c470835f13110b1e30882c680230dcc01b803b055e004c03392a71c6200444b088ed117625644a7895d0f7f1bd414180598cee1172008c06700264a9c718803700760abc1b98011121e238451a8a3d049e38fa008c2d500ce004c9538e31007a00dc01d82af0dea004445887ad11ae093c02c91630bf6466a008c06700264a9c01b803b002224e4483824f12fe3edc8b18297057d00460338013254e38c401d823d22c600443df8912802300ec0338013254e08f436382d500ca00447369611025a252c19783cf2b4e17748814a1b879e39ca1b9d41106fa0dca4fbc6790fbb02ac3d342bf850e0afa36ac6cb26e10dce1b983770daa1c561cd8e6c8dab0dcc367837700ce01941a486ed00d219b4aff88550b0e15121bdc287050a22c21b9c373141a0dec419894286f70dcc506837b298a27121bdc373141a1b5451589e3007a00e4a388a1b24e6209c97b891310b6263a1b9c37b06e6263a1bdc9f7256628aa1b9ca39099a27dc5158b7506e6250c48989c50e661c544724373922600f41bd837311ca27141ce87dd058a470a4fbc9e3096615b451c86c90d9e198c1f98449199e49bc4fb861d24b6171c9ff49f78ada112451c86cf174e27dc1f9866309661b24374853309b62034336867f0f52500a667c3f3096615b436488231042247c40591012606136a5d3d5eb255e552a5c8c24f25791bce33686f296eb278c1f98a0c969b15ccab341158cca045256fc5eb1469117e23391cc88bb0dac33385eb047a1184928845d269e21ec3ce845f1075117622e84692d2618fa230c36b0cce20dc42087e510a21e7c43c829f08c24d3a22fc45f053d290633d963e945f22dc460499d850e1b14380802d0cbe))) (q (q (ReplayFast.packedGroup 6 0x344c43b89a318bd21de16c86c706c221dc1c88bea8eff26cc4d485830b0e3c6c25789bd137e34fc651927305aa20843bf8d44937f160c4d989b9137a1b1c33389a90b0e3c6c257856b05ae0d84386887910e61dfc96a92731c1126f64dc89b31352160c2c38f1b095e1abc4de8cb31b02340c16c858d24e6208497c85131b164c1c361934c937b26cc4d4858309ce1af44d18c83185a310464482d90bd61b0c96649b989ce1af42c38d8d1372268c64749b98b0e12bc4d489b30b06383c6e0927310423c6c6a582d70efe38524dac7211ab126ce25d8cdf0b0612ec6d685871c063c6c27084e70ad626d463d84bb0d7a268c4d949b58cce12ec25786af0d8e0b543d98e01269a21e438683611a6d26a627084bb0d5e26a466f86dd0f6638024d9c7211af126be1c880149353138435789a90dd126b63908d8093531b6c36f862519dd269e58b83631871268e1b8925e93430b5c3bf443b880229021dbc3750cde55fc346822306e60f4a17fc43b09f10b9614a83b705ca2c32121c2ff048510f621e931a933b080c9a9499ba946159c07a811c932f09ec15749958cda19f4345473b861e0b74953416d81ca518a091c02f01961cea056c0eb039205b2002c60d26064b2a001c26327a61d3c0568003000a048a4c3c15909da52aa4bfc39d041525f636986ea8a27290431284010dd214cc289496f8a8e16224b5c3770b112586312868c87c702641f1954d0a51254e2ba844d0026545c31994ee92771c846ec449b8956126a043c087014902ce0b880b292671bdcaf948df844a088c4a148d5813e0d5c1b8837511be243446a890d126624349a788790f6e0bb44be48df86ea0dc41bb8357005e00cc4c3893b11be0a144a9829f0f361f944b58a3292a7199451942ed8d8e25ba04fc961134e027c4bf8953137a265ca08866d0d9e1bec01a8001132a266c25d894705da1afc17a87b91366248448f866312d5266e4ca89ad005e00d401889a10dae06940d1819d12423e9436685e30ba245aa176c357006a000401980310976251c35f832f05ea0b4c1768920932f254c4de858512fd254e4a9899492ff2654b0089bd12a7254c4d9409f8ad625fc4de85710af626b44d084c324b21b4429d86b52b7613d4846809e92ff15acb00496192c226542b5857d2c0226f24b0c9b3006626544a989bd2c0219b44b0936d25f626824b0c995106e4b5493985851359254e3318953107e1fe44e1897f12c226b4ab0899a92ff199c4bf4953806600d43308952931f09ec1a4490d8cc2243447a498981e653d24bfc02f006a11242bb847092eb1b9c1ec496f806600c41b095928e8f0b5c3a3496b806600d4365860092cb4ff4928495985e6207c14f490d921a25624b0c02f006a54324aec4a10cfe52024acc033006a254e36186008caf195c1b3835d1861195e67983611885098606582630cae09824a7c25b04ba01d4014841289031b6c20386750b32113425a8ecd0901004600892fe92970044b2949438022406a49ec0112a7924e600894f0926b0044a5a445180221142264c01109910b7e00882de92530044a1349238022506a206c011081924760088f4892330044799491380223d3a487c0111e79204e008881292170044963486d802221b2483c011251d00ae008802a80ef004403b4903802249d222fc90308be475c23291ce88bf11a422f49039f7a3eec2318fb8920311947d348ff82ba1bb247ec05d044d0b4609e936105a1116e14c82951f39024e049845a91f31ae4adf800091eb1b0c7bc427984b64ccc13c86f091e3165464f462d8dea18b2476c6c91699117637a845c802b0b5c00a48e586c258aa470c6f51a91235e1ca960e91a7198ca9b48d18d8a40ca466c6f71a81231636395a6918315b49c248618d8a21823a3c6650e8d22f6363965891771b2469d48b58b364cf2458c391262d1eb61af87ac89c7138c1f1410982720422457c0e728c5094620e8250902b169c40a48a381825812187c6d3061d22362d189769087055c0ac86f08fd71b14abe47cd8dea54d23d8c6cb1d911eb6365944c8ecb54aca9343158da60c52271c6af09c504260728108800f075c09c80e50a22001ca29475f8ebe544455b475f8ebe0d741b48a4e8ebf2a6c1b18a508ebb2ae42cb8d648c7718f431d86f709664824ac74751836e3faa32cc4bb0cb11d363a685710ada28223a6c9fd0af628a235ac4bb0a76031a24cc4990cfe1ad224cc047009a1ad424b858b0932114c2dc8a2d13ce15bc02680490e9a14b425d8a11270a28ea3a6c9e70a6614ec50892cb14751d16320864709311ad635a960114911ad64fc89e7094622bc023857d208202ac48a46ab8d5e14b232cc04d009214ec2964627838606fc7f645d38ba6454a308c5dd0bb2454a306c7a128024402279d27324862192189c6d30625133e290933688c32a742be8aaa88371b4c279909888130544ae843f78c4e3a9a1edc29904c10dee2c78ae886e70044a5340af805e1d92003c7510fd602bc003840886070f6c20e83f6859f09ec181941525d50b1e25d86aa85731834326848084af00443748e5104fe4c9a063c6d109f101a615b82b5234501968139021056640da031c6d12555002e6f6823d0d9619942f582e30526283c37c82d7050a0d7c0059383018e56447649691007620dc420814304de35bc933879f06a6) (ReplayFast.packedGroup 6 0x1ab447c4e1fa18643542fd909a8863387c2184e878ade15f45734e7f9cf6104a485c101121539ee2fa8ee09cef3fcc0de90769ce707147ec4e1b808239ca218c4311c363fbc0ea906e9c8306d40df81c121e905060a08e40849309248e8841d23a909262148423239508be11782490bee1afa739c0450086427a4f1c9e3220939ae25a94469cd30dc472e4a458ba22912733d07d037e43c2732c08b03f205f2730c143028204e48434e5f860a029270fce1b1c3e070c0df8fd8976f57a45db4e5d867e0f6272cc4fd05fe536403b4e558da60d043774e3d9c7a40040608faa9ca71b4c1a086ea9c6b06cc71a4e45837a07048144e41828e04ec8264e3fa00242140eb91269c7b03240618f9e90d7101467a886b19f138de3429617271138d61cd871b2b02577a719c3bf1e71044613781109c5f06f483d422d809608b2715c29703b9388e1a080769c0300fc7f24ad5818a032c7cd4009856e00223c8c3e709f91d9e1de92da85bf0a6403d8e00845b0b7c015822d25051d860a092a12c8904c6022876681ef03dc09841e9829e035c0f4411182864f74088475590b24e843c8447b8b22540a1bdc37b15a909ae23d93450eaa0942133c267236a09a48bb426784d609bc8b7426584ca099c1388263232d099e132918b04ce46e2132c26504e609bc8c943038ec20c0a710c4492a31387e83a90d9037a3fc270dce1b039e06e40e58fda9c3710c40db81b51fc1000e15a80028a97123c2a581b503763fb2003c47f000d123e70d854b091d386e7f7906f03ae438a22dc45b20463e7c14d901291ff20a447f82269c33528ca894e01ac32026a6e5d601033a50423f0c56d0fc1167e2b79366890f093c2cf8407090d352625a92ad22e5350636f84b50aee511a69dc15b01be0dca17dc6d305f5121e055867925be52243e0863d090d004602380109a033eb414b9106999f013421b842a993f0374a3045398a16039429c4c9582ba15125e3c38925ca05949ca4b8d897a114c2c185608a9706dc2a54b8b847a3c7474e936c9673008459c443b88762cfa5c4c23304b12e068a085e3243d2dee08f8847036a06f47fd44159ea2277420a4b7585ae0b646164a3d8d9628f25b8ce5109f52d9687c85e521bd2d6e60e82d91861087e1c88cc282c3087c0b04b4d87d212740008ee09697037c1eb4b39803e0b823f0c59102ca55649b9405385aa014a0a6c4b10fc20532593c24b27f60d143784b0d847a26e2117c22f04912c0616b805986be0162572c1fd0b712596af583f312c92b7e3238641008e013424f4a59a8e202641634a518d921b34644476f9f921dbc14a829b1f7d1dbe3b78fb48f070d7c3c14a458bca178c91b45ff8d9217fa51ec6df259928e6900906509ae484241ec6d5107a494251ac5fb03b9116e22d9015052e3e82519cc99192a40746494a2f847a26f2005cc7316ee002c6964a2b945616542c88df894572ba42c68ae4944f558c3744a23944648342e89132944717342f29138943f328c50dc391072a2a6250bc6652549283673683cb0dd9281e2e885c9227d1e0e16b969127e618743ea87d30de2247c3db832f0f05280e2cb85951b9527fe56a859315c91d4e137807b0ea527be72f8e5493c745142fd913a8047008c014829093bb009c01482e093af42040de8ffc80eb01d403885448c4717ec214862293a7324c16a8c30927b30e416a8c9a8eef30d416a8c968b03328c16a8c4088772cac1c88b0688030b7412241dd971a2c0459388750b022c9c52c839710ea1ddc5c481dd170255842d18b6516f619e405586df024210ec28b41dd8eee2e2452c81dd07fa2d9433c80ab0801205e3368eb688032c9c1cb8b3908020a1c16c8867049a3d720eec547164e0e5c5bd81dd16711dde5938a59072e21d436e824f0eee2dec090881716ca169c5c08b39050e0b644339305268d205e33b80ab080e145a3bbca59164e21d41fe85a316ca2e040558b390d03093c33b8397050e0b647ae886688032ce440b8a59164e0b641c8828710ea162c340861b08021ddc5bd83fd0b462d945c080ab10ce57949b54777964e0e4443a85010dbe048449e8b650b4e2e040eec77702ca17740ee493d8cf202ac28b4817964e21d42c0c58b0b6216ac2d98b7b17022d944088b8910560e642c08b4a90231b7c1278407102e4af23fdc06d254d1dce16b835906991d062c2960088af115c49e458196f61c845c586cf2ada19b42b58eb71712093c3a08b652c2e29645ad82150e422e345c588752c02162c2b5877310222e042c085a32ac22dc45bd8b650a6a17bc3fd85e6902315ac4e983fd16ca20442c38b7093a7151c3bb8b388ee7177c2518b6507fa55845bd8b8124e6208459392f911690776090859503ba1dcc964927316b51dde5bd8b81096a2c042ca82870eee2c9a4e6c06b069100ee16b803a938b19dc96749bfa54e09dc72e49bd896611241f9936d2c1626e441f85c70ff211aa4dcc3f324a64db24d9d3fd08d926a61f98c8893474434190908490ef240c4a3477f89c212bc35785870b063c6c4d489b30efe21dc4d18dc11a9649cc41392f710424be42c686e90dda144c70a8e1709e637644dc8a49068633c44a18ec121c22e4a4dcc9a1191d268e390877e90ef1dfc2c1858701671c8470740a181420a3c059477f937226a427386bd095e15ac3bf8cc31ab2)) (q (ReplayFast.packedGroup 6 0x30d45998d27080a1efc5df4cd5954229fc55e8a6715a3199c00a47eb8d8a2b443f588d115ee2c040ba95b695ef0b6416b8c2491a3342c59b8d39116e30e23f5c8db11a221c43f5828715ed234659788d11a092b4666a8aa51506295c5688a6a99ab236c55d8ac31597198443045158a2a2fec6e28add1bce34ac66a8def01561a0228acf051c8e3c8c28a932315963d2c5c28db31812373c70382830cd646fa565cacb15ce2b1c5d38aec967f23d40ee4b0182ea1fdc97449a985b254724a7d6331db11fde33081dc88f718ac30e894326023dac4f343f586ea0dc4a76853b0a6611ec349861d0c561b9c12593f90fee0f5c1c183f48f1f199458043f586ae002c1fa8b3f0af61e3c5b08f6b03b91fde0ce821d0932237a3f3cb6b16c249ac0ee478f94a219a4142817511ca1a9c62f80d119110fd66e08c8f172638542bc878f24d60fd46ec406790f6019cb1245158a2a34f223dc31909420dd41b894ed0a7e14ec29e83570fce3c4425694912862036400589a90af611ec5b58b6103ba23d43fb95ea88f70dd41b8853b00160d5c94b887b0f5211ec62f8c6911a6322223dc37506e214ec0058357252e21cc9338b3f050a19a44728f39070606441eb894f08f610c47a94b3f9a262cfc62049a99352323a788c3f524b126a65c98df31b8212ac6ec89651c291f9e18c84a106ea0dc4a7683571c8e3c447a787e7001626a45b08b8703ba199c224954311e926a61ba8371001653b4723896b06ae14cc3348285252e21ec439887d0f52499c39789a905ae23941a98f51042208747a981d30bcd3d4e56488b715dd3d46334828511ca0e0c1ba8f391cbe0d141eb49a998be320c64483f3299d1f9e1b883751e9e53b4723896b063212ac06f80dd06ea0dc400587e716d62d845c38ba703b91f9e1ba837106ae14cc00586c5252e1f9c43992671e7226a462f4f39850a19a41ab82d711ca0d4c1c1816307ae06a43728f389e9f344c6208d2d167f2cfc45b8d449e2353b4723837506e237046478e0f1be62e4c33586cd145e38523f3c57b1e22320c5c387e71c113c462bd84b309b6201c40592d510f2552c47a8dd491a319a446849458c3a18ac4a1968f26022514b48897895a319a400a42a3870a0a8a566d1f1027a4352565cacd15a62b2c5478f1115a13cf6261956a9ce717348a84459aa0e3cf486981bd208d0bee0e89006825704ac17d40b9a0be495c22c80b885f70beca4649d79fb60ad4841454b8a963fd40de90788a9706dc0da8fe4891f152c24789d7038239ca18bcf9306f20c5a7a5c16505450996136827304ca0c5c8b643f587ea16225bac94b1c8d152e0b1854a8b032dd42c048d78b3a56c224dc67f093518462e18610890b167446b410d82720432121c27b04850ae633c8484819319d415c40af819202ba7a4c6c726c53cfe85e90f3039a488a79ec1c1038a3faa79cc371131111ee3728f3886f711ec1bd438f846626fa02bc057072a0e3c6814f398a7e574279bc045007e40fa79ac2a9051a0b824a7c2070a420832309c613129d3cce2b68e0e9e1b35946fec58f1b012fce605858f17e5092612d8064800f409c83090a323b6474c1248006815b020405644638b7216f422994a28187030c06790268763118c91c8fd508ca48b21d6c3ad236e47941d8912e88d359446fe44679f82119c23491e688c73c347e784631fa13c36233846924513c260a3813b21550a5614a82991f5100c60188f08969f217c5a744559ac6347c1ac8c66814b4ebc22a80a49c8b11bc158c2b1233d11fe23f915a9c6738cc78642a389660a8a71fc15f0a8938f67228e3e95ab2b5471e4f318892004a722ce452a02429223fd14d08fe403a786cf0d1e713cbe979886a84fb09f41854f2d8afa15bc6044f29850e3882243c397090d3c8617a83809e3f2a1c526836314ed3c4636e862d8d8a18b2724c6ad0d761ae4489436f86de3922747ce8f1c952b560678ad49cef475c73b80c52081000e06280029c5f0cfc18743df87be3c440db8e2e9e233fdc0da8fe69e1f0d8c2024f0d87820eec88d4ef593be15bc5144ee396be15bc5c24ea79d4e355a767cbe90ae22f8a743d027214607248734e779dc6475a55acab1156e236c55a4b7b8da60c043754849909239dc0db81b51fc5221e35f86eb05ea221a423c847036e06d47ef4ac19d0e2b1c2b88ac0908f40040e490848ea3035caa843dfa122402c0e490dc857712d41ef40699d9e2dec3a8884680cb01a403282bb238d3bae89e909103964372771d0cb23d646a48208ee1827a3b4276fc085014910062ae8588861b4a54200830c85770aec8c8490b8d761ae4485486d851a21b26b6cd6d2bb2353a6b6c5790afa35b276ac06100ba1512120c24100553b4619080029c0301047004ecf96f641fa766c3b123c5027e04f92da80d301a40324ec98042091a156c6430caa0ab2730c647268119063209578828305047304ec5886a105a1e1d3f109f90eb61d683ab0786450a1d6d1c9075a449a75cc5eb0bda384a758cf2915310c16a49830502f93ab61b3836b16813a9e2b78d7e9d4731742b88c58864b429c8ef832523291e5e32387969d43293c1b08a5a9d3f360c6b98d5f090235ea74ec1a90356028c1c04b3186d62cc274bcbf11806304c2408c089c0301147004e619cc2412c09e90529d27097c12d826491f3) (ReplayFast.packedGroup 6 0x1d7435e40fb897a16f433f90e101f51e5e02b8ab88bb712f423185628ba71e8c2e983a10bb617742ea913e8bb7015c23085db06ba543a2edcaaf0afa2ada07dc66f018e046407d868c8ba713042e9817102e606b434785a90bb51a3e2ec85dd0baa453a2edd4311c6618a42198a41266617742ebc5d522961c2c8ac8e168ba705c40b981ad014606ac26085a91ada12f4a5181190c9e19bc368894309ea327c34744c18b8613022e2c5d70ba6455a2e0cac70af22b722dfc5bf0b8a17048a745d78bae176c91b408781ba021a35ed23b0bc6456a260c5d50bba455a120ce0f0ade37020b8c79702e21efc6c683c107520e748a041718f2e352c3d187971b1a0d64b3c8171191e37cc042d3310236498435e84c1097e06c4941808504811e8e2ea85dd22691e5e3cb87211a051e5e39087970f461efe90785e3226d1e8e6c08d790e0e32cc6c382d90dbe17ac9668d588f2f15c44d64765a022075484b453f8cde4b42298cc17261a352a290c5d11ce5087e5f5821f1a25127e3b2849f2259146e92895f705e51466869953321fd145675385710afa354a24fc7651d9a54ea24cc4230852489a23fcf2d1d9d11ee9d7812b8cfe127a07fc43f1c3902ce221843f0d25001e29e80070d7202cc095963d01fe22342d285a10b0a11ea07fc0b3000e03fc00386b9025658f42c58047009214ec299819d03220dbc28a8897113e226c96588a4825702cc00380ff000e192c35c86bb0d66190c35681a30322069423f853f10ea1a34290862b0256244a059c007016655bc0bc447b9296016c25684988257004434840b38a2a11ec003847f10ea14840958047002e006402d817d2aa202ca095cef308fe21d4290851508f6001c29f853b0a7a0d5c2c5864b0c861a3434886e71e1638747618e471ce204ac75281bd1db502ce1b780b31129145642a847e88f7001c1dc864b0ca6190c28a847b2ade1a44003853d0ca63cf42d083a5169612b228ac0070a7611fc73688752c220ff41c1858b0be614cc28a449b86de25e4444888f2d22229223fc179000d11ee2d28f3c87eb580c8a14387808e013424b4317ab9a0d341428a4a81671c8445440078166001c1fa871481672154003c0b30e820fd4003853b1be60a8e3908d6e800f02cc3a080b3000e0fd429d82a3062e3c4410a8386862f02cc1fa853b06ae36342bd86c5062d0e1e3908386875b191c3278690870f14cc6e08dd90af2165c25185e7106220042f78c16862f3c446ac8d650cce128c386887b0f52234c6c342a395721c84579412b956a2aba059c3f50a7602cc6b78721075a37ca059c00707ea14fc29e80b30cda04ac1518a2d0a623742151c66d02560c5cb0081910ad614cc36b837f033a0e1c23d821508fe19fc3d1868d054625141c4897888ff16ec95d8d2088f72b249658aee870f29442c88ac9151229741c38aee862f27243cb412b82560d5c55c8d031b02541441392f720122f6a059c00707ea0d5c18b80b30e4214cc57985911b824b2c70a4317957236346c085910fd5001e00395cb000e14ec18b83ad86fa0dfc0054317800e1efc09596010ad619b41be837f0322067418b8d9714a237546e88c6916d60e1e3358a2e825719b475b86cf06ae0df41bf812b070e1be47068b871b6a382433a9636870f552c41392d525ee0e1c16b885b160e285c608438798be2e9c644412b9a7e344c5d38d44800f1efc003853b0e4237ca003c3f50256001a151c7a3128505c62bd8f3281270e1cae64007800e1efc1fa853f0a7a24ec1ab867f0b5e05bc049868d0cde2b7c1c08e5300ed05be24d86470f45024e23d8a49128500ae47a8661119a21ea003c4750f7e0fd429d85891c8e00ac349935d00da00ac34980d901ba11d4a488ad52c8e0d5c40e83190a765534003866f06f20aa4123802529ea3a740b1858115f602cc4a982a2800f0e043698b7b0dd6221c79095fd0a32146c23f83c9000d00ae40e8475063214fc29d853d0c3a1b84373862b1df2250c49c87e70cde0de40518989035205c40b7802b25361afc262891d01260a3432e868701c207e44a983ac80573be435e830b05520a3473d802a8fcf0d5c40e84750fce0a144bb92b515f71c8467849778fae2094aa580b292a711d42c78bf31c1e38246418ce50cc226ba40ec7211a951e5e6b285318cfe1e8c4a1868c862f14fc33f85af0f461a34348862b128600440248208825714f437f84c30b4a19c40b989772ad6069422b83810f2e0c5c71888690a6204ac9f195b48f7f0fd429d85331ade1efc1be837f2c02572c6288b510ad636043668d5909662c346c347bf87ea363429d8d6f0f7e130c2d2956b1e223564ada8d650c3a49ac98347bf87ea14ec6b78d8d0af6340c29f853d06ae36042c4881d07021efc33786e11d6e4c1c75c868d0cc223d433f8bdb10f623346b2481d89661b142bd86f906ae0de45a8929710f221cc96a954b1aca3c5c6598c3d1b151efe6c083191ade36342bd83570a660e044c4866f12a61efc349868d094219fc6b28dfd2a9620742f347bf9a06314416b8d8d139218ac4a189391d3a43843df49539b1a17443f5c8db1ab11efe6b2816312a50fd629d853329da0fd41fe95cf0cfa21d4736955b0b16147c1c18a410a2b391c1ab837106ea14543f58cd50f7e2bec6cd8c6d15a22fda57dc87102ca55cc57d47bf9a0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3e0108017003e0a3c2284713883a109c7c1414b8296221c389912a8a57228448688a6816b0abc76480b484af14bc730852b009a289c12b42b7856e38aa750c0630c4a12eca38853b2b793a76367937d119b001c3764325919a1f5218ec31d064a42b419091989d1f3a3c75f4e899ca214b212ec25d254d39fe3248e889ce73f2c8e2829723010fde1d6959d2b6909761fb825c886f149421b4e678a5a026427a431d864a0c7418d909c8ddf14ec377418dac5e06340ee4e63897614b251ad21522fe48043b78a34856f0acc15b42a5a33246ec15a902c85430a84152865c9cc31abc2954e55a0da48f426b922e95df403c88b9095225a2bbc892414b8292052a283d1e1216246f4283902e856f0adc80b450795de467221bc4371cfd0ebe28383af078a4722086c10d27425162729d2110a1642da715d18d2045273603689cc8a0f47941d991b68a07140c2834e23847a199414f4dfd850a1be49c94def85b20ca220ccec5083114466b284071b15141628285112165302e69f8c0b19c93756023804d02553746a1686e891d317b433b89328fb31b7c47446ef8da21bba20cc7d908310e2e1c5867726a137163348e62841f1b4c61f40f7841e03dc1064d9b8da603ec3764d2182a24f8266ac8450e5623d2637c775107130f69618bf68a13481c9028509215d302e76c8c0a805717ac0154bb7aa163b025bdc2d925e92dae22692b922e52d2e36387168193101c0644b0d91620f1415f4b0b840e12441054b078dbe0b6498f4afb878a3c02232cfb308ca45ea577c0c51dc1193e323864f0d152b9635786ea95672acc8dd4adfac82571a3c8d2d716161e424a9d3d100e90cf619e895322852ade4d690d903b241ba55acc3702ca31d2212c07b0849291635686b92cea0002132c27104c90d2608c811b06910ba6896905b05d2442a47ec05b11f906fe0df8eea927735dc67c83611891157e49d855f06ba0d9c53b4945928a437c89f81cb212528be5178ab4915f22bc54d81cb1fd9265e2f18996945f29145174ab5948a455c2e6914e956734a48bc8e2b1f8d24f649e913f127a437c0e7900c915f073c54d43db9fae40947d1902b206222bc9cb83da8f5709c43d5491d923a3c7a558c0df10512abe3688984867b254c19e4a9ba07243d40e490be94f343fc86981cb1e7d297691090d1039643f250fca1f1412287c2bc89de80af015c7588ab8943f15ec2be89ce8c470e5c50f45c18c4617020dcca5d037258c252ed0f503863ff24a9c9531c8242040e3907494971b8c35f4a2f8bbe17248a949ad839a074c84549a18bbe42424cbc5df21b925de638853518f106fe0df81b9036a42e20dfd0ef037e41ea4a9c1b9036a42fa060c0c10ee302b43b8948490db1bfc229886d0a7d251685d8e66927b24f487881b7206924f60dc81c31ff124ee53c8ab706c22a6a48ecea106be0dac55547bfa07242fc0de914287c30f843df42298452082248ccaf71279244e7289355068e0472469c24707b1052e09f814b210d221e0a3813b215102160428170867b438c0e59096810b130444381ab010a0f640ab81ad01ba0cf42da84a91245222625484ab2531221e0b8833d15ca0f54042485bab863b8a123c66f055e0aac4cb828d048d1efe04c812a8f471e8c3df481d897a031a3fbc3a507a91fae5db8bca8fcf3c4c6164797acd257546f9475f81ba3b7a389c13d21251af636286c30d8e31ba24fd15d23ba47c48d8904921aa06f47684187830e13da19ec49f010a1af40d581ad0982037419e84ad28ee110437882cf067e266c9e3947a899719a43fb433d88a6159c2658713067a0f62389c67f08a619bc40946bd810a05cc0b884c10b7a1a3e25484ab12060f62311c57b0afa2af219ec4a9095624640ab9299067a047224fc49f010a130431194a328f606b2311c3d502e60e922b1c36106c62c3a24fc0850c4612f42b08563093e2e347308187193e13da311c3d50982188c2de8173035a327c08b4623a89e0e92042c179010916fe2f18f90893f16fc24f45e1968a07741f98b408ba742548a6850b22a9173e37c89a0810b1c4c04245cb8ace158c22985bc8abf2aac1ac8a8689831a3cb2441718982157a08bc6d125f903ee1a18e22810b174cb2485d30f7e045c2e9808502e203ec719839f02e606b40d5947b01ba055c2b38943297d045e2e987bf0ba6045c2af449f8bc2127c2e585cf246917868aa915b0b8e454208bc5d3022e59222e2c12f00d1045e0b88085169e1b4c2e285bd02e606b40d580dd022e175e4a186e88b8b12a42558919022e01dc3158e548b7f16fc2e245d389821e8c347808502e2174c2eb8173035a06aca3d80dd0ace1abc71986e90c5210aa2ebc7a30d1e16f43af84a90956123448c82150f4638cc520842b02ae241c2eb45d3969e4fa46b640858ba61efc2e980850abf1af42e485d122a902160b8808508a6193c2af85d32c9219bc0d6943108821a32136c26d0c4502160b8808502e606b40d580a30ace1abc72886e90e7a18a494c40858ba602141d080fb87820ea48a04085810a174c1d080fb0bc61e5c90f449fa472178491d40fb874245548a08057156214d4559408581f605c42ed84bd0ba6021493880c7030e3982042c171097a176c06386ff0b7a157c29f828d074202140c3849f055e265c12340fb82e2174c07d927108a6) (ReplayFast.packedGroup 6 0x43620ddc1bb038a3fc2136c1b92285099635886ec84c335147b58d2c84a32b6447a8adc848b2b7c24b424382c622ba07ac0f51225051e2b68146837b06ec4d6419f8366188a0c0c5c30a4105e630e8264810714f404141758b2a4b4a02cc66500b105b636f877c82d70edca4041578b2620420a4c03304d9051e36489bc822716646a4409f8da22dc204ac4210a71020e7308a2680a31b244dc403f82be0042016c49127ed00060288083005a190caff811302fe3e24000800f9dea15c42be89d48003027c04a8113001e046c9ea808310c600044bc80510c8657fc7b28e3b1dfe393414d88e2801f0144016811302fe3e24041805b000259cc03084ad08ea190caff8049001e0134023803f0e9a1f7c7598ea51ce21d3ca424113810659cc321805100b6000404a95ff009a012447c803f143e1fa41dc8f651d4a3a343ac816d1e99027e000802d012a014432195ff0106011c02480610326060447c8f89192a1d342808f651d663a947388e8d03920f1c17182eb10c63bfa04ac001000e01440418061012a00b2028c02d0002020c0cb856b0d76190c35680510e22066c4bc809f252a218c9ea8e81126e246c49f88b911d60b641c880ff8d8603be1b18174813f0ee4000c083005a00041f486b90c861ab44c2809f2bfe0b9c0268049167a287c0b5409f8d5a1bb4016864b0caa190c0ce819703360aac04f83cf1e85027e35d808300be17dc122805d2509020e077802d013e020c0ae86430d5a1c4478586ea81df00b4b3980df0c96190c0ad83730d19027e016808302ba001c04f843f0a8a01440ca88f8813f0cdc0418007005a110c0288095832a23e464a40839e4e00b4b3986ad1a761bb2028c19d005900fe9ae847500023b542808a1f04a23e12016c64b0c861a3407780950c861ab4388802d0dce3b0c1ec80ff007e14ec041851500a2046ca2240518206195435d8643061e0a9c0284083810600b2028cf891296058c4bc89b7124e1eb4461403f805a59cc07781590be618ac00880950c861ab438886e71d860f6407f80011ada3b6c79d8f4d00a239c42e8814704de00fc7cb943729163e14752841d037a027a041cedb01063cea07fc0010caa1aec32185f709d606841559623061e2c6c7768f251c5a0a5c2f040ef8c86192c34680950c861ab4388802d00020fa432a86bb0dce3b0c1ec9295288a3a0415394511886313c62688f928e2160c42f86c31892312c76385d10f75025632586430d1a03fc18480950c8657fc0778655033e0aa4089885b0bba59f2089c09503123e2207fc02d000e025447c8ed50c8657fc5ba80ef812a3cec01680071db6192c32180ef0d1a020e00085f30bea4b5c7c2841d008a020c01a86e71e9a051c8d9826f25b63e1c0d98f19266e0c8475240ef9db60f2479d4095834600b4b398007087e025432586550d761acc32186ad0dd618740bc87190e360e0c0c88eb9034a0c4c15480ff01de161c1c09611266e126c7244101922228fc15f896281df1acc2a28ed502a6392204ac3b9005b59c404a802d031602540168f8b0342515c0d182ad02ae000401a86430d5a1ba4388827f284211dc77d81011dd238ac021826102920dcc444811301de036439f8b1b0e1e0dbc38983a70ece090a130c043000200d40248047009a1c3c1b787130ece3aac712829504c1090e747929e82930dcc06c890e8203000401a8f611d5e05247168eed1e4a3c1c213829700860982016c095005a190c0808f8b005a291432985f70bea162420089291baa05de030805b095904060c8937c805b00b404ac44b0bba16fa016c6430d5a0254388809528da3a2c52280010bee0694121943d08ee3bec0168ed71d563ac4b3e8eb5084e039c467826927b100b604a8f8b0d5a1ba413f8b1929da16142858875020212ac016817712fe28ac1ce94671ee10406a6481008a1702547c58b1928da17dc121837d034a53b470e850b1f161ab43748efb08ee09fc58c8e8b0d6612ac246802d0e2639241b7804b000200d47158e4f1e8d142e4e68ca4812b3e2c04a850b034e037432a833f285e0d141a38643054e2c6472f450b812a0cfca179421074e3e2c7458a45034a0f2c58c8ee900863bec7158477000200d435c86bb0d5a1624a9f941f1c3a1c4c94f91651d1e0acc2f18e72812b291404a81a70b123e2c06e86bb0d5a1ae4a9f85471f161ba458c8efb04fe567470e802d08ea38e41b7800f0a163aac72587711d21142e28583bd0abe225407d450b8bc63d8223bc0831d7e032c71241018c961c644f785e8812b1ab43748f8b16323ae477d943d034a3a2c52286530d72195435d85892a7e507c70e84770e26025456a8b4f02ee242c0808b3d1dae3b4c2858e90969f000401a80492842243c7158b4f01c61cd4171942282032c6435d86ad0d7254fca0f87131c3a3a2c52285f30202242c1b79547009632947158e39013e226c00083e907923d7a5a7c6550c8650bc7b34b3d800227444fd83f314291c4e389800096372d3c42f8b3d1635052676381491ec13a9e4b6892706c22702387c70f1d4d3ae62fb944506f2588a745ce8b28c93ac600083e925613a9e76b813f1d2138ae13482631dc9329632586430d1a56743484b65875a571a4cbc67f09221a42453cca709463292324c64904620972450c6ff2519221e33f865d09161a42228c99716c9)) (q (ReplayFast.packedGroup 6 0x1162c3881718b231b463f86751a1d00de2b58165027600dc34c8827104a4bdc43e834f06ae50442b581650d32209c97b882510fa0d3c3bd882310021e9458d829307260a1c24280cf11ae08541098403008a24841ca80ab0cf20b0415582c2872715ac5d2835182ca1a6441392f7104a21f41a7835d17310d3e0b290090726491c1a783510c661a74386932287270e245cc435186a2252c9bf40378276164405e856b188a0e4c01b887318ca23d4633858718a62304630439386ae0d6c1ae8b1126fe319a09dc591017a15aca76813b173a319c1ca887105b62c4209dd4ed02ca1a64411882725ee04ec5d28b9507264cec3f082db8cfa0a9a09dc8010f4a11341d38165050e0e54242867901560b0424188d726ee20e410982c3094a0114352826326461dc448b9448819f16740b28287072a121433c848301560b0446b900926ee20e4067841f0586078c1de82db04c604ec490878c817b3bdc2c583fd0ad602f40b2878729da16244bf850900b22e7c6118c6f0b3d14260b286850e360e0c77b858b0ad650ec410850917362e5411f8d408a1315ac0b2943b104e4bdc41286d10df21bf4143937710720b4c5ad82ad0892199c27085090f6630a24bfcba518f24cd4615478787fa38d21dbc721188502f605e856b18da31642c38c810cce1b4449886850e360e0c63e86c30f0e0c445d08c2515ee0a1cad492e9162e0d5c34795da817b3bdc1fe86fd099a02f40b18165156a25fca7686cf1b96312c62c82150cda265c1db497f899a162205ec4cd0ad602f42c4486796120d8c61540bd8d0a1c6c1c18ef70b160ff4a7686cf017a31d44339263162d219ea768c4b26521f4c97c8175184902f6266936f1042209c40592f712964e1c1a880bd050a0d6c433945118921a7468e40bda70e2c5458792450179252e1ab837f06a30d4499d8285161124de259844925c124a604b8880924f074c0e690ac922735641c48d12921f0a0c3d3490b8eea167a113c409128d06be0d581af01b6089a47ed32f133a12ec73345e9800e17a247cc61d2b550a9ea4095ab0882567411282a6919f199c79847498da2150417f84f7297e1d2472843038606042a461c1f311f922e6003926c915f10d471f48a189ca0ab217ec2fd0559226e003854482a30544a4e413184e604c2443c57f26b121be3d088211016582c17588ba88cb11948be486d8cce217e35e870c90bb0c14034460f8dba183a42dc8971136227c30688a4906b279c5088a2d0c1a28ea40fc9b71362269430689988c1f19dc127860e902320442f2912f212e0c8488c4811a19a47b419091aa8fdf00a42084495892a28ba3f5c5e521251fa636f8e6a8fc30d841b18af486df0dbc72146f3891a531a356c67d0de632043468c390d5a312c612862518fe2c345d046f3984a31f4a0894ed0de618741bf8c4b18722c5c76092fb0faa31b49a18c588f0f1c84625431191be0c421dbcc7d036631b492e83f30a6a451c1db88488efb1df44d3836b06c22cda3becd3d170a0d7c64047718dea371209ac36f02691d9e1b2947d103e1b523acc6790e7f1be495b42a786ea52041ec9431048d02f69c381dc811f130c22b905e80b3023ca768dad00b22afcb08808e80b336b465c8be1072e1d6462b82d51b561b1c04780bd06ea34245ab95a90af6366436880591b4d02f60478cb917c20e5c3ac8c5705aa06cc6d589d11b4e3424330938106c2005493382210bba15ec6d28d9916760bec3688d911672016444180ab017a2d5c11b90050cde1cfc1534759811e27443698371067e1bac46f8e5c8e9f0df486d408f9aa22f8465c8d090e4236aca08881706ae2c346d4408d811a023c05e473f91be591a38cc1ad035651749a980688e2f1b4425d82ac8e270a1416b835f0fc11c4614386db049e58a2387c00707a51afe13a873a8d770cfcb3746b982e6525235bccfb06c62d22359d5531a051256221864f09290cf636195a8837b0a1c7b1419f8fd6286c0cf8aac83770cf40dd81bc8227101c08946ad86c20d74625465d9ad237946ed8cd11b8630f469246558f761c5c0b28d228ca709347188e0a86d30da459b426184c2344a325d5f11a060d9c62046438cce19846d74641850e20d2311cd0718aa32dc4d78bde8bef0dd4320401382ca1b1416b83610e1a004c439863d2ae117d6964923e811f023c1734051847a0142284c5ed0cee1e1a282c5090a0a394a2f9ccab049e2f4a064c6db01910ce61378e29067117a636986ed05ea10722f0c0d92501170e2f682871c4d16fe0b2927a80030004450428f80020a3a2ccc001110d164e00086b685430004150453f8002348229cc00110d914860008a4a810f0004043450b800214fa24dc001293511de00093e0889700044c44039800200e2204c00108111076000951e87730004ae84091800202421dbc00128e903f600080fc85ef000417b4089800202221b7c0010fdd0c56000831481f3000407c433780024f92189c00127ad0c3e00093e280ab000402a4309800221ba17dc00110b903ce00080f285cf000432e42ad80021afa155c26328910a6e54f8acb154d0a5e2178f02852b1b0c644426d845a08d20e7c1cf2a1207140e08fe8839f4cb48ab41bd867a06f455b8e4120e906ee0e38ab6837306ec0dc81d3038e076c7f741b9837606e487181cf202106ee13681bb05f6) (ReplayFast.packedGroup 6 0x114c6ea83f3080216844248a1d1daa066c29a90c121ee40ec0608fcc87431c844e4806900b6011c0248061043a0e845168173041216a425643a18e0225ba1c9c3a100d2017402d80610d9e12b486d83fd06fa3b541c943a1809a011c0bb88150b1105de0bb8068872753b49bd942d27210e1e00c801700360a4435d82e080d301a473683a10726011c02689f92b8e24542298a2d13ce199c22283870b16091430e86f514820d3c08088350cee196450e9241104620ec143899287430e4c034804d008e0e843368e6d2b3627e21d0cb6513e90e4e0348393074239b4336805d00b6011c024805f00c25044aff819d0322081c21888ac874339b4524439380d20e8473683bd0dea1c0423a805d00b60134024805f00c222b448a8393043a5594516957f2b46264c007858b089a239c0b182871482155c33495a514850e860348e6d009a012c0238a41122a02ac1d0939d20310ef639089c8874324541cb896886b315dc2df41018bd617b4518406982020ef403483590e4223dc0348721020254b41de835907320e0c4b695db136e1984349861d074225321ccc72113750d6643a858b0cfa54b41c1839929021a4c265861d07b619e41e689db146210141ac895f088e17ac39f43db91f622cc48488f311de222c19ec57d06790f3633a86f5079a25c445f8893121e26021e6c67509961bd414383a1112225443ee895a87430a1c33a86f50dba093c2e1872d088e3b641b188c682030ef40268a4114861a4c51d861d13ce49ac80e8a110cb22872034c069020253b4524410180d2292402380492b725044b008191033a1614349861d074208242c5883480d319f403483db146d01a633e83bd07b6262c33e8069079a0f6c4e0804d1482576c471891106b60b1408043cd8cfa013452095ef2c2228fc4c586911222258c45486f90cbe0a1c9b289de80d319f41c1806929da520449f898b0d260f3447140698cfa0f6c4e0867d07b601a449f43db8cda1a42034c67d10c6017402d801d00be01841ed861d132a1a2c4c583f913be19bc0348e5f11c60e0411e846487b70f6c336866f131600ec47143db8cfa1a421dec45513f227c41de89f50cda1b5ca769263132a24b44b9899f1196187401d43bd88aa0ef44fc80190036007403089cb07b60fe436884a50a1212f417d84fd02360b82284c659092f125c43a44a58cb221d42c184978b6e1c84b08899e87b727c400e806113d20fec1f9849707b627b400288db10de1b4c49643db93d221d402e80470092018444685ab0aba27ac2a28899109214d487b90c11186065c0cd819d079e07241ed44978afe0fcc0268a4113e6012c2529227234a27b43058497249e4402252c3f3009a012c2ba860d244e182c8d24497911a27ac92289ca89070a0c4744455808e01345b2441f943222a4939882125f222d44b1440394521c844d843bd809a011c2c584970b1621d44fc4395880a252412788f2872708740b995a2859b12ec16643599e1e23721a8c019002e23621a7c04d009627e452186830c350b6e7268f45127d0b0610184088557114c2b0818515510a3e36e89c4841f06b4ad981b083df0b6447c92f483bf0b4c16a820f055906be93986f708920a0cad24175a75e07bc0fc81a6811b1b349604069927e0d647534001800202340d7835902ea160c034855f071208541558b3b08aa077ca4a8c5d0b462e9463c8597015617bc402877b03c2048461541df82c6165c5d28c5d0bde4e6c0ef4069800201a46474175800202340d7835918e20a3c22a81750abe31741608c7925ce321a160c0010b4a21d4647417582ea55bc155417580020a3c22a81af042a02341ac8c7118f225dc62e85970af2128c2f3882f25f205d4615428f811a06bc1ac9561012106be16082db035e00040468d570abe11542cb86f917b20a1c33c80ab0f4e36120d7c00113822c6c33786ff051e14e42d381ae858300046ab8bd9035e0004046816305b6157c62782d70582558422a42db8002584c0d742c18bde0e543fe92551eb10aae00081af8426323a046c001187e084c0468714810b02140bf881c811b0004b098d4a80031c8400040698b0606ba000c64b2ac2195c333864b00d20d8433e8b1b0cde1bd467a84a3011a15f467b8583055600040d7c5ab0d71023603483610c9633d432b956f19fa4b9c49d400199ea19f458d866f06ae157c2cb8cf50dfe2ee404680ab2082411ca3b85a3000206bc9f685c4855733d42238ea716360a0432d8813177205cc95186790abe17bc05587fd1cde4932109c64b1a960d646c6409180d21c846474069989e30bcaf88069006e558462540699886311462880371896313c37a8c2f10ea31342c585ab0abe2e6414389f6806f313c01b8c4505821c2c2af8c2f188a248449283511d7a313201bc547185e313c58d82130556157c2b88c51006e1bf434283fd0cde438443a86d1026a024447f899700d10b062268c2f189e15c437a870718a2215460d8c49189a0b6436f84b52a2a213a155d61718a1084e6238c511dee162c62688c1188504ee36884eb0232374440440cf987e313c5d28c2b18f2319c9618c8a817b3b149e586e8808b2a1453e8a7b14fe4b9c54040378ad602f401b804529da320463e8c250d8656a416d8b16808b00dc6258045162e19bc3564045817a00dc63186f9050a31f402287211901))) (q (q (ReplayFast.packedGroup 6 0x73a1edd5ab088252021dec0f302390e660a793ec872b0e546a794ed070f0e546a783871b3e368c33e88752c2232dc6838abd17be0b641cc955b0b4e36642438d8e873336846d18d9d0cc20e546a78d071cda0e0cb088abd10ea162c1be8e4710e2188c1de8b54872b0e1c6cf8cb717be368c33e83a7072a363c1cc80592c121c521ccd2c31a0d0e566d196171b460e4e1d38714870f368c736838310ea205c6d08a411b3a1984312867b1a0e0dfc62a95ab0c462d5434995b50ad6391c3c18433091a12b4a60926c86ff290431286d30f661bac28f807524da0d0c49a437d86fa379c1ca839906e20df41c38cd086fb37a4a768d691a4a0e4c56b83890d9e0e641bf8b6f06fa31b43c78de286ff0dfc1cc43bd8da639b418886ba87330e646b494ed07790f361e983d50336091a1dec3991ad233441c386d3067e1bac0db8e5c873350441cc43a19cfe0b6cb2343998e42379a1cac7211ad10e4eb0b885529da205c32e43879a4a37a46f38c6d05b20e1c5fb93810faa4bcc33e839316de19bcad5861d04aa3adc6f243939bce1b1c72380ee870f0e445fb437381b20c22098c1310f950d4616c834c869f504440b800715b64e4430e958d14fe2a4474a8a66810b03ccaa2400f801e0212191c00f0e910c460078310811f003c0474305801e21da170c00f1b350b6e0078d3a859b003c4444291801e175a07dc00f01f50706007868e836f003c46f416b801e05aa0bbc00f06e50306007842a80ef003c4a14069801e115a030c00f1271017e00784c880bb003c3f1405b801e248a026c00f0819012e00780768093003c4814047808e178c4d040478fd6432200ec44900b1006e0ea9080803307048034017ac020644a08400f80ba013402480c1001e14cc00b85d50bc60d3c32c8a41148628742f686db12d205dc4f38323259a28b42c193e9103a114c2e9817f1335005e29985c90baa011c00e86af00d256e40bb88750916012ca96867d0e360e0c37e84a1002e006c374880906260cbc02d805f052200644ed88fb12a207bc4b840198dfa199c00c405f8e4226644db86c305c1016e14095b92a5a0d4451f8a3724e6198c41188e91221007643a80690a6605dc245801d286a1b6437e806900ba1b443748809155e0ab418983872859012e16686fd0942286402c87210cce1b44374880913560064189404780d2016c03084ad2b7254b4299804b00920ff4b0b8b3b1426227c51284030bc624144ab86d11cda1bb4090824f079e420a007c0c100d2016c030804700be56e42568b3b001d017e02380c12b7229242be89e6808f030402e805b009a017c03082db2b72011c77c8a2d0cb229044e48a43097a160c50e8177289e2e344568463036e1b4402e805b009a012c024805f219e4284863860b21aa1b9c72c8189130506de0908968808f54b403484a100ba016c02580470092017c03084ad07fa585c59d8a13113e28942ca890512ae093c090897b060a4d1c7ee90710f8606dc39785e685b70b6c060806900b60184adc834f07261b0c32c84ad06a2585c20f439380d20e4c4ec434fab7229243618a3a85b7030416d8a3b00d20d3c1c9c05b00c212b4b0b83fd142a1124427882125f2229445a895a85b7030416d89e7069f0d3c1a8d5b913bd0d3e1a7865900b10d3e03484a1096a54b41a7961713b6225c36d8971288e25421a7c8750a0254b42a384970b6e1204b08839885b717ac060806900b6018425684750cb20b6c1a78a1d0db64b344b4832385b2264a16dc05b00d2018425695b91dee162c736804d1482585c18c86d10cb219fc33185eb083e0b841a886eb064639b41c195ab067e25e41ed82db050e23947b1888e86a3016c0348061095a122c2c58e6d009a290436886590942005c00d83130dce0c8c148897906ea0f6410885e7105a4b24939859f11390c8e390854700ba016c023804900be01844618399112a26ac42e86db259a138416982ac85c31c8402d806900c212b477b848b0b1639b40268a412c2e0c6436886590cc617ac2a384a100ba011c024805f0dda1ba4189801911860e6444a89ab10ba12d436d92cd0f760d4444082d306ae025c15684e7034d006600c801700364d5450682e105220ab412384af125104063318936818301a402d804d008e01840608393095a58041d083fd102a3bdcb0b858b0202282451b8a291182277a080c6f51daa01345208721020227ec50289fd139e28044d284b524e61b0c9aa882112aa4e644974101809a29040808a2513b6230451841018d8a58043a68ed5009a29040808323072a23d443c880b25f20ef402c89d5112e33fc4a843bd91824914509432380ba016c025804900be018451089d9142a14d436d92cd235a433c191895a872b1c84b00874d1daa013402583cd072a48c41de9226879b46948d683bd87e614d402c4395809a290402e805b008e012402f80610c16207c42d9355060a0e54743836111d624c448d82b50d010e86034960100b601842568475094201340258047142229244f38797069e28ec77c83f3244e40f48d2860b22023dac41f91cf0ff210942364393803a01841fd40c1803a01841fd839314220e840608a488743161451689e70cda498c51d86d711ce198cb41814681830e4c02e805b00be01843808a3b074222b44b78a1100d2016c023804900c228b425689e708ea) (ReplayFast.packedGroup 6 0x3a40738558801b0034a2f409d820202742598395021621cc083410b813a12cc1ca86630892282c50784b9096e040416b804d0d9617ac37b926710a2013c2bb836111ca1c341a9887902d21edc45e82f304e6050c08587570f261c9439b860506360af4129409d82020b5c36585eb0dee034404e878881a301f4080883710e603449b68107809e04162bb836110d903466d180d124c63702068c2d706c23b9a04ec10105ae01f4365854724ce02746d192631b820d843309541069a1c346618879063e1edc45e409d809a17ac37b84490cc62144301809d028e013e0278df2813b198c37b85eb08922144339810125aa0b5c026861d0d9615dc1b0886d0ab2243443d887902ce05a448f87b726da180417982ef141e37c41f58143021618643ab824d04561c9203ec04d02021b2c2f586f7001612cc06889e513c22d846898665047a0b5c1af828505420b2478e938d053e09c4082807d013a041c3a182f30f5a1e543dc87b502ce247c93387890c024fcc1f687270e6e0c9c159836685930d7c16b823d0cca1874365879b0f3a1f943db887b0c020bcc17784d9065e4d3c8c48dc0820b0a141af82d7047a199425986cb0e721ca43a187930592041417c829f0f361e643f287b70b9e499c177835327e605a418f80310e660d9c30085f107da1c921b3c60904a50be603e809c85930a141af82d7047a199436587ad12b205a404e42a1896610bc214861f083e36fc2ba88171b8101f61af807d089e0be2068c00b02021b2c14680d0853b001c374428d847a198c0a340d18ade2ddc057c4030b9a2302050c57307e6198c22486cb06ce1c34467887b10f2247c3d4880b26da11c4a678145047601f421680cd1cad021e2cd855a809b04040268395010e37cc05083611a5902862bb86630d961c3443992671a5a2ff476c8cd6810f0134027d263001501360278101010e14cc29a8dad009a135c0508dc124c653b45b08d1300763562050c56d0d9619842fe87e510f20284386404d820203442b686cb0a8e0a741648dc10b1202bc5b0804d01430d84689404d8cc21c34430887b10e6365c48f92d50cfe16bc05085ff2496484c7cc804d046e1114150828d2aed0b26931941116c20d5c3a38d12853b0404564829d24c653b43678b611a26244c3c7429d820215b425986cb0dee37040578b610cde3adc5f58cc300a636fa043c04f01a215b408086cb0a8e021c6e08589015e2d842b684b30e4235641ba82c9046e521c41b883f053a4b5440782111a8d0b261ba8d3329ba56ac15381b703810a762b68837107e4b54397954b0bce25746cb40afac4e4d3a043c56d09661b2c37d866d24c62d84332823d2706107c41b883f10820fc496a872f101e1e7caa585530aaa13746cb863d088a040c083867f05ce021c2f384a11cfd021e0b1926316c208f4332866d0df627941088087012e02bc0d3835706ee0a741648d58810f388c1ab81a7010e1a42068c1010b1a36b42e480d124c62d8411e85d124c619b4a088dcb1d3a001ca0b910881a3162c2c88ac90b1a36b42b685471b82162439085d11ab208740b8915d000e25d2027c4b302021b2c22485730c1a03442e3804e828b12cc2b983f31176051426d410198e60eac62f8a510ae64b2c2e681008757172463988c118bd02de14282d707e602dc5c5883d106e0eacab442f989660a1416b87ad06a61f543eb891f104a494426c855883bf21d424081df0b4e11d469e41df9a220c4417c81df19410be624088751cda1bf42d1846305f1077e2408d431cda0e0c43a86fd155634d409086df1a3e16dc2f792e708aa1ffc69593d1263a12f419781df0655120643a858b0cfa16c42d596171a6a328469e8d1f096a1b7c688927305f2115427988210da2101497c930888eb21d438a86f71a8639b433e86fd2c222aac65084751a3e0ff469a8d11096a49cc41092f90fb222d461f853326a911d655583110a8e11d42318d2b05f2552cb039589104511b69c580fd0355119627c84e309ed0b86170807305210be668f8d3d1a862e9c695413b823604ea160c4bb128e018c29d8717058214b421b908d05f251c21b9c66d06e61a4222bc64d10c9115630e8625203a1012188cbcb08ae2ef41fe83111786115c5de8bc110ea16cc53084650da211543748bbb0a6649cc41092f9116a2ea222acbc506222f0c5e084b50dee187431284050db62eec939882108aa2e5c3ec8ba888ab115c5de8311178649cc411891f178a21d42d98e6d0b1a11542368bc90d861eeca43872106ae08dc7178bb888db53b41cd445588ae2ef41888bc324e620845e285eb10ea16cc530858d08aa0b4c966823f175111965e2831117862f042c68bbf0a6a4b2c5dd445786222f0c22b8bbf178a2e9c5dd445788ea0c4437e8e6d10ea56e45e484632c22115a231c6d10b6e12ec29d8063128e1ecc204839b0a5a4d5421b4311ac260c445e288750b4e2ef4530956f17821bf45d4846502422efc36882fb026a0e3c7188405017a101c84785dd0bca101405e8407218e4314847855d29c2152a188cbc510ea39b42d38bbd2ade372c2318465177e1b44188446597824b9c5dd44639792115e3908bb888ab0e0c736442b8e1e001c29e86e700924704349442586fa49cc6f0441f8d9254a426d440da6de155c2248394880723042e4810087f351dc9f641cf8bc6)) (q (ReplayFast.packedGroup 6 0x134038812d05b2070c36386c31cd22a120e1c66725d21eec1438a6a825b2a745558aa503862a9c3ed8aa280e353b4b0888751cda0e0c02285a72ade0bec16982c91c6201c41888a9d080a2a7c5518457172101c637c8071025a2b145318ac315761b7412782871db21984396412d8df2199c09686970d862bac536894f159d04b6333937525d21ff41438a6f14ca2194534407195da2b1c5388ad31e0a198c2238758809b007c3688e6d070621d433e961129da2b042d38e69054e1184177801f0da239b41c188750cfa58442d3857d1cd22b0c53d82a70f1e294a022c58b152e297c5468a8b152a0a1c2be86c30cce23d497488730d4e0b4c96a923f05f62a4a00fc17910ea162c73683832c2253b42e0801f152e297c5468a8b15221bd431882870cce221c46d88731526561c2d38a8e803f53b4b0885c102f201c473683830636187400f83d90de202cc44d401f8cfa53b4b088e6d070605e443a85c106361874ad58071065e0cfc1e5804d05b20c5c3e992f70f6e21fc128801f008a1b0436282ee808b170417c82f1020608ea00fc33f009a584473683830cfa56ac18b92f710fe1f4c3db8693065e1a3432f94ed0b820374a698049003e10fc21984a9025a52fc374852d0d8201143868aed0daa296a0bcc0710cfa5844a7683571cba0f6448e8177abb656ac12380dd02ed01c673683832c2253b41a38e7d07b20d5c2e0807106360c02038d611068e0f641ab94ed10ea39f42e0852b00e60ffc09b80711cda0e0c33e83a70c3a1a4c42195ab0de21baca709477000e4cdc36086d32ac212340bc824b05f225ac24c8e0105d2030c96d431b8636299c56c8aa115ba0a1c36189a886370c6c5768ac703be29c4880958b1db10c6e362831b158629b455386670c810c6e3628f6b0cc2298c3208a9c86032a5c5468a911ed62a52026d61129da013455542f994ea29dc5268a8705b203ba026c04d1541030e2ee80c285df2bb454381df0f1e296a175c6b10dd506d60da85df201901f637f807c85c31b4c17042c98d620e3a160c6f9160d0af6037832285670e5c388402d81b200b2123c33f048d0a861578a34853f0abc559416d8dee05b214dc6f716d50a2e894908906424442144c2890bba17648994289a26e179490542538a82150c025423b834e10040d842399c2a0034707422b84721c04115836b06c22c7a11ccb2919420d7c615422b90ce3062113d353295e4caa109c213216e43b40e591fc8427249c87481d920e5014e36f94cc809b29dc36286f5009a19bc75b840500a62a8c556956f042612cc552405394ee01341138052809b29dc36286f50e02293c48e804d154612c45538a8b0bd608f416a940d1dcd0136380891d155a21d41fe956f0b160132029c6c50dea19bc75b8405155a19f443a95ab0b162a2c188861d05aa1b74029862d09622a94ab78aa2844f29dc25886c50dea1c0448e866f1d6e101455682138cfa56ac54583110c3a014a0e1c8750dfa16b429d86d11cda1ecc16040a18b5a1bf40508ea082fb001c9aa41699c3e07720b3ce1f19f9051e0d4830103590516a2e81a6828703f40be410b8dca0dba004c1c30011041e0038105887e3252080c43901ba53a2074c0dd0095034621f8544819b2a6c057c0af03a207347f040af9fe2075c83a40a18da2089a04ed2910e75026e3128062812318949e8407fa5b24234731407d8986501c29685a50811013614d8aa48067084c048400d80660034696403380fa498c01983f30cc60034149804d020226344c88d4b0142340c1ba807f101a247c3d4936d1f8608dc04b82ae80ff00cc08084b30ae601f4931800d1a96026c3d083f30d96137c26d809d0fea1ea43f2887b00fe4db204ec57307e6198c22485c708d5026e1f986cb10462084412891f101621f49b684df00ff0bac4364033801a344a009c66f1d6d003603e804d02021b2c2a3800d0bf2004c43980331b46498c6e0954106c21c32019c01310e6201c3f8804d001a17ec080823b0bf200cc16b807d05261b2c2248105009e12cc2b98fc31176051426d846b019a0bac217809d0e6a49f4741809b00fe53f204ed263148d004e026800d0bf6040411c85f9006601f414992d50026112404e8a0f015e013c2bb8361020a2d2c91f887b02ce05a425b80e8815f02745078101009a01f4006801324ce17ec11c85f900660b5c14986cb0bd61bdc06880af0f1212dc25c854d0a92013c22482d706c204141a9887b051603a63d4872708d611c43a180cd013502be507844925aa1a840278577020a156443d816702d21ea42358471085a03340578e8281a302745078101009a01f4006801308924b542fd82390bf200cc16b82930d9617ac37b84b5009e1e242bb81050a1e156443d83dd02ce05a43d4872708d611c43a180cd1d0502be3a187df0e4e0f7423c860708150276080804d001a01f400986cb0ae602ba009d26305ae1b2c2f58da30966499c2fd85f90a8e3704aa0836100261c3456488791016136c04e863d089a0d4c6cb854f1a3a368c6e095411b5a16bc1f185892459027616b86f70966151caa083610e1a21e496a861d2496140c6d686f719864e646df840f0b1e365a006c09d050e2fac06892d5013a0a24145863d0c66040416b86cb028e283c505804f0aee0d84082887b10f2247c3db860105e60bbc1f58143001a) (ReplayFast.packedGroup 6 0x39b41c1867d29da014c03880870cce077433795ab1d6e18742be863101e2300480e8c0c81e3111c37c82870bde19e47b740878cd6013414294ed003e014c0388e6d070615f431888e5010e39a45d14087888e17bc33c88e10ff901c66748c0f2bce3b62029c04d29da0d5c72e83d9008a07741b1835f190d0136b08801d2ade21d42d3801f0b1639b41c1867d29da0c440ef8071009a199c64e8d311a3615f409085ef015611543ff87fd100a1a4cad593f50fe61cac3bd94e128ee0774932870d03c604cc14c8846809b01c4a7681df0622584400e956f10ea169c00f8e6d070617ac330804d06ae39741ec80452812505c115857d00a61a4c2508087088e17bc33c87fd0fe62384a6595d716662cd41f48583024205a2043cb311865014e1158625025a1014425805310060b542f7812680e30c4400e956f10ea169c00f8e6d0706324c682805900e21894096840510962134127840710061cc499f40719926016436f81210622341405586790b1619f434995ab09422cbc14182b92c86145a026d4ed03be0c44b08801d2ade21d42d3801f1cda0e0c18c804d0da20bec09a82d3059238c420280530d264f44a7083cb0afa160ca7c40538c3a28cc09693e71096048440185ef1a2d0136a7681df003a55bc43a85a7009a18743128f6b080a345480e8d22809b53b40ef9611003a55bc43a85a7003e19f473686932b565384aaa9477026658543789355065e0f2c0268777166601c461a404d8afe0fcca7c855d1091007633e94ed003a077c0268053010e342c69c80f106fa3dac30e95ab0dd61b4c46840f19a72326ca7681df06224f44096857d19a9021e02694ed003a077c43a858b2c22021c46d80f1192e327417486c30f763262078c04d29da00740ef88750b16021c46d805307b20c4400f961101e203f4361959710f64bcc09693d10de2001c32a412d8c3a1894b1d40f1810e1124a76801d03be15dc029804d06221b4c35d86eb0c3a189420285ed0cee0954422872b11c22cfa043c05307b20074043837113a5021e00e805307b20dd459794ed03be343436185eb19260c4400f88750b1603c4618812d0de214cc0038086825b18743129383080a20dc3f6825481e34d540be8533010f05b402c4053809a53b400e81df2c2239b4197833f0796011402984a1010e03c461889d3165e34342b888c481e321d42c5857701fa565c07888730d4e4b5491f40fd90ea162c46d8d2718760ba436387bb1a6103c643a858b11b615dc26586c32b2e1eec43d87a9299e0fa40788c3505d230da078cf49118a040c59a94711665021e68589191a7230e459b80718afa2312029ce6d0796013434986e71e81013600e831110ea162c736838329da0d5c0268e5d07b20cbc022877d0456014c349861d0c4a101412a92f5108a1a9c2fa89d280a70d5c72e94ed07b201141a38345009a007c43a96111cda0c64038401d803e21d4b088e6d063253b400e83571cba0f641a28347008a0134029807180e2162423184ab09520122038c3190e321d7c0d882cd01e2118c08e4053803e0074a7683571cba0f64022877d02ca0d1c73683190d261b9c3718077098211440c780fd1cca0382026c35707b215ac02686930dce1302026c56b06ae53b41ec834510ea584473683191c8e118c36882cd08d901161a3867d02ed0076a76801d1c8e014c026801d003e39b41c1961129da0ba423f8e69123257343e9931d008a15f402c40458afa32ec1598045268d014e02685710039013600e94ed1c8e013400e94ed1e46007cb0882e908fe402473487d30fae2094029856f00b1014e04384b5089236e466087d91d45013600e801f2c2253b46048ce31db21f4c98e8e4705d237dc1598653268d007643a961129da0134029801d1b6630246fb8e0719c63b642d682e90faa373c1be87a92bd50076029804d003e21d42c5961102ca01c480487d7104a10342ab82e9003901c643a858b1cda0e0cb0894ed18062ed417482d91e962fea029c01f10ea162c736838300a60594096927908e64cec5d64053809a39b41c196110c86014c1be82e919b237d45ff82d90d8656ba029c643009a21d4362870d10f621cc3d4926700a62ffc60385ad17da575c5f140538c8601347368383002a3b646128cd902fa3972026c01f10ea162c736838329da013403880530cce04b41be952f176200547348c24825b199c224835880a721d42c58e6d070653b402993a91c420aec14382d9176901c6a768e6d070621d42c5801f009a01c435382d9025a014c7948bb4825b01c434e94ed1cda0e0c43a858b003e01343dd8e6915ed01c600f88750b1639b41c1961106320aec029864300e2301c36180ef25d22bfc140866f0b32118a038c2bb050e573497487d30d8608fc6704053a9da3024671812110ea162c736838329da0a1c76c82b300a61f4c12693f51c621fa4705404d809a33045f493351b6501360268bad037a32ea026c04d17ca2f8c36187e8809b048414382b31ec6014c022c7c91b61007e43a858b1cda0e0cb0894ed02f2007c022804d00e204b416c82e904a2070c5638a6304762b0a174c8751cda0c642d6846284a32b845718a6904771b0cad641c3a9da584443a858b02f2007c0268071025a39b41c18045038629c45738ed9096a1dd491f41c3a9da584443a8e6d070605e400f80450b16)))) (q (q (q (ReplayFast.packedGroup 6 0xd242a2415786320b6419786f51c62362c2f6824f0dba22c4022870706c61874a738b512b5612bc17b94dc813b286c1d2872102ae0f4c65981d3044e0d8c5a8809d1c62362c022861d12f90276337864904ea0272113c3a507a61c840e98cb305b208846c08227226217442ee85e30bca47f48fd91f923ee133c2ae94e10861089e1e99677044e1afc18e415786ae1b4c50d828700a6233465981d31af20acc09086df1b161f24a6640eb874a0f4a056c39105b21c84143867727ce4bd4988860f049e095409e826f067603ac42687c70e621d2c3b1876d0586049406293a502ae02b218dd31d05ae19dc143824f0dba22c415f934d04aa0a3ca6682c32b8209bc19a80ed018a1434211928a862f0074590403180625a42179c5ed2cc50ba60b994a481fb00f4055c8752c02205c2c58d0d080a19ac18895b90b0a17b433b82831a4e34e449994f6807b0a1400283652c0221d473688170b160e0c3b985870b0a1f5c4128241066200f44588db71bd61e84702403d97ca2fe43d08c06800b56e418b86cf24c653b4002803d05d20bcc1fe956101fa02ac5a442f3807a0ba493194ed2c0216145a48d5306fa25946ae42e9a9da1d046bd403d800a0c5c93194ed05d207746b58d55050a15e4389866b03a6585c6af8bd50b1e45d4411882711d24bdc01e8d8285d3001416b86f90d9e0c5c93194ed0bd60ba46a682f3050a0d7c332823d0f1e220c1c1940b10a10bce5a08b45174e2d0a174c547000a1b3c18b926329da0ff477b80fd0b160e0c3c78b4105fa2d12002c6cf062e498ca7682f3063607745a08b45174e0014b1c8b42845f0ba4117431ba9da33cca768cfd051a33da18bd4ed05c60be63a08d812c02161c17c42f3a9da1d0467d4031847a1994365828506be0b5c3ea87d3123e1e743db92511e3a4e3436a82f3085209bc018403d807a4fca184c23d0fca1edc28d43018c761f4c3b942fd8d9e001217cc00d1b0d02360468c7c85e3119c7e291e885d3505c9fd8ae483f70ba40fd914709aa4152046c2ef1a720e2416b86f9050a4fcc3ea87d3102e580470285871b5e0df43358e09011a21d46fa85ad2a923732177d26303b9044e36d811285d307ec26984d920b10ade72a82b72456136483442b789aa134c833424382361b643bf84f683a3037c02540cd856e0a9200dc243019a006c7fe41cd839a07447f542bba8f611ec06a42b98da60bf2153c6d305ea0ab214bd23b0bbe48e213ec1dd001a2e1a017c271005e032c14b88a284a30fdc2b4424184a233a4336824119b6498c0ee8ceb0cfa55bcb0495b90dae338454a8cd3184e1c4c64e42518e4232b400e8cea848333ac120801d19590906120872119d1090640b8ce70db617b4b00866d2b721b5c2c28cd3184e338465e8c9d0d9a0b5c966423f8a820f0a050c8751cda14ec36885b1014204ec47e423ba47217948ad408781b2021a0becaef0007174478491af21a6476c823817d000508ae03b869283a71c5455c40af815e07640ed81d31fb1078e0ed81d91fd507867fd81d720fd070e91181d7206d06f60ad898e82fb434c8d7832123dd05e6a7a84ef114105de77e824082db00346dd41698bd61b2c16a963482cb17ac2f68db6826b2b942b4412da4ce285a093c4330c521a4a07ec71d0b66560a05ed3f92aaa1a4a05dc57b0afa0e52055c3830f1d021e05d867f0611014e19f837107a600741d28371067e595a026c9d72109007e00f921d0b92486a00fc5df0b9a488200ec01d036e007a022c2d9050e19dc127825526224f9c42681c92ba5007e00e8e6d079e1a4c37893d1016652441fe8c94803b21d4b08831929da007c00e85a72ade013407e805300b2021c0228be9175a2f945f386c3024217ac20388f1070e1b4409a80bd211e17742c190c6808b021c00e956f00a6016407e804d003e53b405583571cba0f64022822b0ac60b642438dbc8157007c04380ab009a0a1c00e956f00a6016407e88750b1639b41c194ed024e330465e8cbf0d86198436d8407025a23d4974887905a64be417d9269072904b60298875003a32f4a768cc1009a169c73683830cfa15ec1c386d11cd23074153878f1645049e76c82b302421f5c97b8dbd1b6e1de443f88f50bba0782043c01d2ade014c02c80fd009a21d42d3801f17ba32d404382b31b25014e029808701fa013400e956f10ea169c00f867d025a01c4093412d80a603f40268875003a169c00f94ed02ca04b45f88bef067a2eba0b2cdd319960cf46eb412d809a007c0298087003a55bc43a85a729da19dc09682b31b920cf46e3412d809a0a140298875003a169ca768ccd199211747348c1e824f2be45b18b2505662d9a043c04d10ea00742d394ed06ae39741ec8045024e0d841af8b6880a7013400f94ed00a617ac331808706ae39741ec804501e21f84582835f1749021e04380fd803a55bc43a85a70cfa189430b8e310d2610cc20884ad00521fea043c01f009a014c33185eb01e2128c223801d2ade21d42c5867d29da021c6018c13019219d4432861d100656ac7428b04810f007c02680530cc617ac07884470df20074ab7867d0d8615f4386887b10e61ea440092672bae499404b80871bfa5484432828115fa2fd4abb95ab0d7609f417d4087809a21d400e85a7003e19f45d99349160601c635d82a680a7013400e956f003e) (ReplayFast.packedGroup 6 0x30d47608c2082af0d6c0ab421fab1a31ca0abc28525c501460288741102e5634adc8c7f18fa316461c837d0db61be429a84b115ee548a028c21f24c61d0436788172c0239b4adc856b07060df40288d0b16b21e3c6d74051896214d436780510df20b5c0ab84b10a6a498c3a081dd17061b6ca91421f8e82563464187411b6a1d049318b8706ca0b8c70495b91a7e02dc0054051a4c61d0459b80511a71074636f81d083df1d04a7680052b1a312c2c695b9188e14d462192cb189907463658694837f03cca4682ac82b711245e341578f1e03f2098c5111af10496a7682f881db251421885df092206fa062c5a1275902b6778839d140e57ec8a140a782a611da04ec4b10d920b02033c94700c609fc1a440458b2a4da201bc0450e4200dc0338e6d1c6e0e0c1cd8855013a15c40538131194e357c36f84b505b24e9a053c6310cf200ac2268cad1ae61cfc16c86df096a1c0c317409d808a21d40338e6d073616ac1c180370e420a1c3808cab1af60b6433086c30a2a4ba2033c01d008900de022801d0e161c1c0228721006e18d433c815b024a2084736839b2c2e04c465384b5058100de033870b06c6011439080a70bd61a8c34f809d10424be46c1882b073603b442a815706c21c0439080370da6163428940a7818a4bdc033870b06c60d843838709008a1c841438701014e0b64076937703a62154b0b81d102ae12d416088210159055e0098b46815b1b7c8b980ad049a055a0e8cd6105364eaa062c0670e161c1c38480450e420a1c413815b013a0314053409d8bd60744736809d1af5074631c86a325ca213c2a981d30b16215498c8d7482b718dc33c812525ca213c0e9813190aa585c6ad41259cda21d471b839b0b563572062c2d906c219f437e82870dea1c0431f844502b61aa4092832f03a20314098866f0c920b9a0e8c4af006e11343698e371ac21894175928682b71b7c43a8e6d07362154b0b85ab1ab611346b8412585b21bd43548125049a04c422681579c6e38c46b041319cda38c41cd96131af904961c882d9050e0ca43de925506aa1544076c0c50cde39b443a8eb7073616ac6be40c58d6e02ee736809dac260e6a033c36306c21c1c38480450cfa1c8414386f50bda19dc05382d90722093c36e80ad109a18fc354809d04aa0a3c03381ef03b9019e30e827300cd02b61c882d9050e1cc43e282c3257e0ca419680c504de0b4204ec6770bda0a1c37a809d0c7d029e38587090e4239b443a8e37073616ac2d88ca719560a6c654409d909a19dc2f6867d050e1bd416c8391049e1b7412a828f0d521874310806703de0ca43e08e3716821f345a1406780ce06cc38a406787220b6433e828703a6585c033832d0f821e94161847d2b562d0a033c13d0a1a03b419d876b0249011602280670e4232cc76c92f710fe1c046c393b711e90116390806706c62d4433780451d6e362a022c0670e42192c1b18b511b0e17ac36983611de232cc02281b3015a187477786dd049e19dc16c828703de0ca433f87c11aca1f346ac4067808a0a1c0298581013a029c33d8e310c4a3adcad582c90cbe02ec098839100ce30b2098cb0111ca0a5205dc70102ee0bec05d4067872210ec10f8967048215f445b8067269d029e022809d00a60a1c053813107060e44677821d0cee55fc21d8cc308ba0902098c053008a027405386c70b0206cc14386f52b9a1f543e987a525e61edc17681310636330c333857d11c904c60298581008a0274ae692f710fe04c447a8e12826315f46df40a7808a06cc3908287185a3c4c4a08c8d1db219dc12786dd015a22c415f87d5299a09c43d292f3027a0b0c147833b018a04c204ec0530b020a1c380835706c22c747658f130cde087475b83d9191a0cbc2f68677049e1b740f783290cfe317c3e087cd18d101161d2809d014e01141ab870b163a0f4c12383d50e7a02a40cd945d0491011604e858114361bd4ae687d50fa61e949798157008a2a2454c88ab15d21b1c2b8831b002a2bc432f8eb6808b029c50d809d0b02055c1d282870e0208846728c830d8e0114706867b0c4a56ac0bb8b00808b22c402282b3065e18746fc842b0de1055e0538a1b074a055c0e883d507a6056c99982a52746035c02484a90455074604e85811436573497b887f0fa6029c0e888f519122b446dd41d18ad615f438280bb1b76317c36884bd06ea0c245b04157813a160450d95cd25ee21fc3808e311d6e0b2432f82fb0f2e217a054c3d3068a0d1c520862507aa1a4c09381d0814f02742c08a1b0e420a1c3808cb303a600cc976822125ee360443f80a9014e38c43128d5902ae09dc46482fb110e35ba0abc70127a235b443640a7850e074c65992ed0faa1e9450d83a51b1619dc12786dd23320b0ca66825b014e047cb3b962081530a1c0198cb325da1f5497987a518a2271c4e18381052619bc0ab82271b1619dc12788b1008a0afc14782c3066a0ccc21180a922c9089e18c8e3114821894a09864904ba185437884890052001ca4c4157863232cc19788b11b1638c452094130c92527430a848928ed027650d87210da60274197815706ae0bd41138cb303a60b6445882211b16360452087b30bd20bec457422786e2055e029809d0da6286c3908cb303a60c641a1834102ae4ccc13a92a714821ecc18a8029004208cc21a8593045a)) (q (ReplayFast.packedGroup 6 0x1304219915d224a09c407180bf0959038e8a48035085e04fc02081492516206c88580e325d607ea017c079027e047c02081b3043a13042f180f50de21ba48ae86ab085e10cc7be80492292036406e8035201e3ebc892807b005e09c406582b52c5e09d488b40f5836601e410e9355098205c42d785e3027e0104280912501ea416c3aa88590a6e07ec3b48c9f1f5e048c13482632216510c88b40f5843a3b742d7935500f2047c0d980f50a5a02141eb82050c262bba042c6e3010901e60f5821d02e207ac9aa821d2b9e059c1018079020642644a3832f07aa0d5c1ba8b81069a10ec33485811e921f9a03cc1670402149c10181f703d60874ae781290d6a01e4260844107ae012406e81a880f31bc41a283a7036606ac0d4837514821a4ca2a827929a6019403c8bfd03f60adca6885e30f56410a0f6c125045507ae42a816703d63bc45c0820302e107ae0b381ed03d6557c0f8426b843608aa0f8cef1243e172491141e78dda0b6c3744167a19e059c2f1909482cf433c0b386b5209e079ca56826d084e430a0f3c50103663a24355852f0a5a431c37481e703e20b6c21e907f1fd6432c13590c282cf08740aa835302fe086c0ca907f04ae42d40f990bd06960ea414880770d563df437882cf02cd0d4e4a380631cc6086c667426d8a02040c35a90cf295a430c26b85c921a6079c38f907e84731adc1ae8368804b1bfc20485a50a7d0086010802504d90016002823883bf00140ef4033800a00ca000c0050001033e00280ce869f00147b6434d800a14c21a4c0050f2d0d060028b1a867f001428a4177800a05da19ec00508010cee0028e96866b0014b3c4333800a2212196c0051c8d0ca60028f04864f001478d4325800a4c92191c0051c290c7e0028d56863b0014676431b800a32c218bc00519410c560028ce2860b001466e4301800a302217ec00518250bee0028c0285f300146e442f7800a37da17ac0051c150bce0028df285df00146c442ed800a2bca173c00517690b5e0028ccc85a3001467842c5800a375a161c0051ac50b060028c16857f00146ff42b3800a35da152c0051a950a760028e16853700146c64295800a3762147c0051b810a360028b92850b00146e74283800a383a139c005070109be0028c8e84bb00146ca4249800a2fa2119c0051b6508be0028cc0844f001462e4221800a344210fc0051b7907be0028b5e83a300145bf416d800a2e3a0b2c0051b71056e0028dfa82af0014708412d800a377a092c9cd2a7212b2065c0cb1cad04560f9882881fb001470140b781b2004414840ab832655d2050c005170a0d6c6bf40938f9e0c12028c00516521c8418b8b2a809f00143599678807b065c0bf8566807700142c44017800a305c6788b911c2d001601e804f07fa372c367803b24c61d04a7686fb0cda19f443a80a12c02504400b88552b1a3a742c5856b0812001c0ee80bd06e64e4430e8051000a024c5ac8b53165e294c2268bc68127001401d92630e82024c1be8b3302b62952049c03d0076498c3a088ed07e6212452b4051a4c61d045878b130c1a2c5a027c03b24c601443a08b79007a19b497d8b6d03ba23b402c403d8076498c01e84cd0e82563413e403da4c656e45bb403b807600f4027883305c6087a027c03b007a1c04adc804e811b0c94049403dab7200ec028803d1a461b3c736958d1bba0e0c3c78c6a807b00ec01e83fd0e820df437b808d1a2a1b3c226831105060b1433c80ab0e9e30d2055c365022a03f2046c74106fa0d6c14283951cda21541c1834f1216491a01ec03b000a53b4adc958d188d00ee05580510e82133433686d7017a50446e5808d00762a0c63a8855190500ee09283570d9e04b401e80b70076016430e829c807b1d0401e8e08825b1b3c93187410df6342c6978d3907e6001c11e822f2306178c883408d8e82133433686d7024a498c05e8dcb28221b3c37d8215011a04b411e81571a160fcc117910682af0d5c1c480b70f06001c02c412d899a1d04b00866d0dae0494046821524c602f4a0881a51b961b3c37d8c5907e608bc6809120824b1d04a768005189502aeac6812d29da02ac002812511da3132055c12d00a2055c266822d11da31dc055885529e62a120abc12d09661bdc366828d01fa205c1208d451c263b049cc87d2825b055c09694ed02ca56346214165825a12cc0b2958d18610596028805907fa0d6c142958d10aa314c27f8a7a82af04b4ac68c5e825b0b8c266815702da0b5c00283651cda0e0c9f986cf025a03f20abc05100b2055c07e8d1282af1b3c0029411000e1ba430e87d1192501460f780510dee12d40ab81d104661b3c40b8e6d0706089c0b2878f192649cc1108822844f205c0f7805102ae0744adc86cb24c609241ca8b73044e2cca124c1ef02ae08cc73683832c0215ac40b805103a212d42c6926305fa2d7459786db05ae173c180423383a20b8c02895b9001907460e88dbb01fa0bba0e8d26303a20772113c2d705e5074607e81d0844319ac2028483062107460289273104e4bdc1138cea82cb17ac0e8415783de0884ac68051099a12d49318817045a055c58781651862316c3648e79183908b60068c8882af14d42c692732596209c0ee8c8518764bdc279815718ca585c54242279d823512110d5b903de01441ca958d24e6209c97b92631626) (ReplayFast.packedGroup 6 0x2ec2db81bd0366576c13983411c66141c2f2828b114d04960de86e7024a19f4aed8341025905960eb86d127a21ba40af816483af00ec0ea86f1024a13020ead6150d25035e718862512c20b2433782730682075435786d101ae00ec3789615051107563128e3110a609dc375407380e606a4a18948083a70de408d81a701460b849ae948082d339b42dc81928163150c0b48b0b040e02c41154169843601040b441cf937e38c20e6c3b100b105a603b82ea82cb27340f6412388a6168479e40958b422e3202cc09502460924091828f039a0c7c0b4813f042a059402c839b28fe097424280bb046505a6091828f02ca215402c41658246073418f828f07260254091828f2c2e048c12e828f017608cc25a86f70a02073418f86fd045e0e1436f887502ca0924961821f148238c4312824d059205a411386d306fe0ab437484bf29310736091801d051d048e39081cf024604fcb0881cd0129048e09181cf812a00dc5f541cd806e2f32091c1b30245072e33f90e107b60dd4ad58049036e0f620e4c37511a5071e0288ca9195e032c65541c5887213ea0dec67d06d900a61ba83d8804300a401041358c9e04d20dacd3719be0e44602412f827e04bc0c58197091d063e1f9857f08d5056e3128a41091a1a4a05dc01d017504b67a0948104e5015e02c80570e4204b41f9815a808f011c1ef8451039206d206bc521024a1a4a00cc019037902d639082fc815f1c349748f2f10f5015e6b3805907e635ca00fc2b305de0b0c432831e803704fc0c9801b01ae04fc00f93ef00ae06740cb819b105259dc1098265252a02d41a04057827e007c9f780d71cda015c52e85d514f1015e9f7882904ae02ba00fc75100ae04fc00f81d9039643ec2ef90fc80af39b402b90bf0b9a42e2057c58b1ca228ac155804a8033063c00c8fe1038a422a00dc0af003506f60de87be8387403488a82b5224506ee0d9804b0b7a06ec0dec6270ec906ee0d985bd00961efa0d7c76f1cea07720ccc173007506567e985e31f61064e0dd820b027d048609081e3208e075486940878d12021a0c7c019038e076c7ed40eb803a03aa09fc18f003a2ab409f803714e5063e0e98721027d003e25e800e8313129c1f7846a808b0e34022401983b20062039c073057900be13f802e830f2b3424f4181886e4f2a0bfc3750799059e13082a482bb1b4423241558422073a094c2d90251033606682788273063c0c3412b896a4d2a05cc1730172083208ec7bb11b63782066d5992666033208ac6e92a6214b2083c6b108960992080c323051a08f413740fb86460a34137828f052a259417940e58302047206fc67f09521252066c95304b501ee020822502ba01dc11593d10209012e50189fe8083057408a812b01be10fc16d804b120e097c13d86e5068a03ec066807b020a133418c8e6d1c6214fc08380e504e614fc7788341082a47fc83190ad1f8e46ec02082cb23e9039608284cd00f606640cd81010f223bc41a09063215a47cc69491f501ca04e4181410782560e8406f815d087e012c13d873d033255da066c11502aa557c09582db00c6001c280843f01be03ec0ae804b068a1b9413d8907063256d401a83bd019a041c2628e7a820f06cc1fd810682ab04ac06f815d087e01249f6404f8e42013a0a8c75b28d104ae3738692822b0f3c1ce83cf0256045443a412b8dce037c349410786820e7477890ad20c647cc14f875509b2066c8fd40cd820e037ca4585230a3a07940f4964f0ad204ac7788341019a2fcc8fe41498e4201441ad8316827f048c1764043827e0ed4021813f07664472021c3a9027d0106021804123320544856413f827e05241e091ba82930f2409fd11f077e44c2063cafb225a0f248da400f8b06031c2e58189001d04f61118225009504a636f878a8247007438a4121838642f208ec611047503d62c185da81d315ec2b8837c80cf019c35a40e38a3207340f0409d8bd6027206dc1a9035a0ae408e40cb8cd606ba060c457257902ae02b839f226102566898221003a1c84679408990ea27ba03dc07b01be035c04a822504360c64097811b032a05fc27580db09da139405f806d02aa0eb43498e7f13361b9c18780ab0616022422f82f1078a0cfc0e980c10196116c0e490eb05ca4392065c13d168e048419c40898d26189430e83ad011221d470c95c725ae00a412c80e301961c8419f8e991799038e18f822703de0924268816481973ab41db40c1a19624048614095a4da01ea044c9b5051d01ee0aa807b02aa261c0448095032a064c277811b1cda150411580772b6a591c37584ad037a3bc414f83190a160d0204ac19501120f4c0598048811301e4aa881f310ea01e41ce407b820a08aa03cc01d2cb5005e07e80170529018606e843f009100d6a6e82af1a661cf4ad5844101d100660eb8018805f110c0af804a804f178c01780790a02038c03084c102e211042d780350a4a12b42208625082600a4013811f036601ac06c807b2cf62bba03dcedd03660224a16905b05c60f1a01ac44100f204fc08f850103663a24296914d098e10f42109149006a025403580d901ba403c7d7807b285a0b8c7d7912500820f1c82d92eb221658bc13480ca812b030482d81fb01290186314862b00c1038e03c811f0a021bc437486ab1cc23df42d780e30d26049ca4740e38366))) (q (q (ReplayFast.packedGroup 6 0x40268e3080030074000801913de00e40204009800200ec00440419d8a00741ce8ef124320fd409840198002002429d803a800300e400c831902e64f3c02080d30a7a001c04784c32b6a000418786e71446041ca1881a68083007400c93cf02e600e493680552c2a04d403b8153073a064a01cc0190432086c11580190432086c03b80c1001206140cb949104a200ae01d84ad0da2071200dc01d073900660048019030a00e4020801a803300e4015813f001228bc02580410032006c0c8818b25021a4c73f8a2300da4c54373830d0001012e00e8039001200ec368839f027e0c6400c801b0116050a01cc02b00120c6401c8185029e0eb4025803b016a15a2025c6d1077100e60158009145e00e401d853b266d00e60158a2f0632054c085833722d204d2015c04b005610fc9f78007286200e49a99473034d00e600e80568057012c015808300b900ae1fc947700960c641dc86af0a5210cc256806d00121abc36986d1083614a41ff802b0c8e3adc1f2402b803a002401d83191e7a000401c802b1c661d7451c405d9cc21ecc495404b803a012c02bc13f07f20e7c00c85e10035012ea3b8132808300741cf4009801201040729249009600740b8839f0119012e02080e5001205c421f9249027e14ec003804b26a650c40d8404b803a0d2422c4041801201040258ab107324fbc72d404b803a010400496770d260eb48af837b00ae14ec370805d24ba0732020c01d00120c6402580410732503c34980f900ad010600e8009009602241fc8057003a04fc0208751073e0ebc19f812081130074004804b07f21a4c1d6862924e2325402bc2970bb2175491b4043803a0a6a004c0c700121b4402186290a8210e4a5f84f48087007400493cf036650c4256806d043605c429d808902ee05c429d86d122b63f548ed83c90086015c429841680af007452081312465010e26682e302361d848354009803a02ec19680c700ae50c4256821b01b205c445c80091e1a0e740214009803a456c7ea91db208e484c14c8009073a488a02bc01d065a18a4219843f087252fc0bd89ef245a48ec015853500ad031e072821904d503065728041297d02ee0b98671279a159435783ad2c2a079c0b840b58dfe1abc261849a815f02bc22c8191091d02be0c1819d01c502861f98058803f19fc87080772b55007600e801f10aa1c52046c13f00324e3c0dc407380e6020600e83a480e7007c1d140558dce057c068869280570a8c179401f9cda21d402a839b040608140fe801f00b2585c03981bd036619f40e980a10da61504015804d819a26fc3f78a40805719f40e9853310ea162c05d86fd1c6200ac02685dd0102014412080b5015e111c08988650cea326c4018e84810300ac05d8081011a03046ae8b4301962f3a060c0bb0e420f040ef8b0d067502366b08721058902062ee8081080a0b640468bd7006e0bba046c72107820ca40ab82fd05ea198c0464081822603042f9824f0e420cea015c02b0e42077c19482fb060a074415f82f90cee2eda026ce311d8a046c26682e3010202d4026810d20ae101c057ccaf0e420c72026ce31211e101c02680ae8103046c266853305c61b7c063812b20de412c7ed80e7021e0204a5e40c782360b8c063854102360b8c06486e70d2650c40eb81a909c20a9a064d11b20a6435c801910f02a20422063c4cd064241444d183c5022102862a1811b036612842ec85e5014102d60288ccb175e032c66340a184560384349806d0c4a56643738aef034a0c32039c1bd2c2e06cc43a80bb06fe033401d832d2c2a0754373806f95de179473b402b99f20acc01b8bd0803f21d41cd81fd037a585c02a86d301760b84376806f003e00ec2609431028d007e02a86d30dda0cbc374861d0f6621d41cd81fd037a585c2c5867d0706046c02c81d302ba15ac03980a1005602bc00f926f24e61a6c3538b7d01de0afa00fc2871046209c40092f7006e007c0b68ea9063902be05a8bd680570e0c43a858b0736585c02a86d30f661ba430e86ed065e06f40fe80730142046c0ae856b0cfa074c02c80bb005602bc16c80c715fa0bec07f8c00818f49cc279882715f2578c5e740af97561c84173402b96f6014412081c701960524662802b0609028602c8311080a28cc97a82550d4e1ebc422407380b21b4c374861d0f6621d42c580bb00e634642028d2f088e128c06440738da61bb419787b30cfa02ec0e9807301421c841428301062a0bd496182f681432f4c65588b11af901ce11c80a080ab0154b0b839a80ab21d405d85b703fa081410181bd036619f437e80d7019a059431480730d5e1b4437086e300760cb40a584c128ee50c406d81ad03522bbc02a82730bc6031c133829329ae4762039c6fd017619f443a85b7037a035c0b2862b0c521874066805903fa08141018383024a1bb409684a1095a5854a188689017e075c13980af00e603cc27281bf1e6a05e2057c0bb10ea16dc0de81d704e60d5c37685330dfa15ac09d84e102820ab4169830b05520a0405782410cc6033c18d8c9111ca306a067c2410bd602ec39081df062a0b5c04682e6815f21d405d85b70366162c057872103be033c19d8329161a055c17a8a3d057d02be74f866303b2179c10b878510ae1c8c36180ae83b320c441692f324aa0d4443541d7834e04ec0d6412d90ea) (ReplayFast.packedGroup 6 0x87400786d102e2130400b801309ea4b64a5f8e5101de18ac166401780120874007817109821b4402983190872005c07784bb169a018a00bc4ab02ba046402d400f8b06045c17484c108724fc2004c009002e003a004c6d1005e04d40048223044a2614115843900b500260178135027e1b4418c803100d60ee40048a2f01c6039c29684930132038409c804680131b4418c806b077202fc2b5813f0f66133406c84ab01ba038c0a3819522c2055471e812f015e002489c909705be4172018c02f026a024c0738a2f006200ac0d1814e80630c640e084a90346012404f86f1010e0f82017c02f02e2130407180e70956024a017c6d10446089414840258d261a34250865f2bd9008601893f2803f07fc1f0401ba97e01545724017812a56ec2c186d10136251c29d9161004a01fa009c4fb026a13da006c00d0002004c020804d0b1a1f6a009c4490cce236c0c78124801b00043f887a925aa21ec443815e800b04b40058059000218740a88f6b006e01b2000c10f00b2198c00080050bd60324006821d044a04fc060810901e205ac33f80b4801b032408780590cc6001400083750cde17ac0658029039602d4251800d0ca219ec2fb94eb262a02ec04b80d5049e004c349935d088e128c00b81c3231e3c5480f85dd1c89005e22384a30baa178c237910d1d760ac47ff40138d0e00bc88985e3234d00360028001039601c2000c0010066030402180cb01120cc400280cb0192004c45880ba8003001406586d3018202b416c800d0236006c2c180170f6602ec00f80011d42018c08f861d27ce032200fd0e105c1005e29d80168037046c02f806702ba005e0008543003d003608780cd0d9200141bc86d30cde003404584b3002e08d41188eb729d5005e06580c105b21be405680430192006c4df81cf0176093ca7f83bb2331003606680ad01821b4c08780cb0142003416e80c9003626fc0e780bb049e49748d0400d821e001405086c901960b6437c8379020e1b4c2f5841d018e1b7c258814d0252040c979929500420d0c00f81cf002d00160028053011a032c021803d0116003406380c11d821f5c412927300b10036060803d011600341978043000a1b4c087808d0cca032c76082d90faa1f4c3eb891f104a011406684bb0a76046c377816709f2296430e83e90ad601642c585fd0d3648fa022c08b02421b24041403d801a0cbc02180050da6023408780cb011e04fc060804f1d821f4c3eb8779008a130c03482150dda001c0559677007a0c32022c13f0196031c04e80cd01ea058c022408f80860014369808d021e032c0b9808f018e030476087d3013a033408d93e9097a160c11f94a4801b003404680c10196031c36f80431d8205243ea87d30f4a4c746f7824d1c6202ec1c580c8801b010c002808d0196003425d853b0db2030405680991d820b64520852d0fa602ec08f931d02260caa041c0cb2a9612cc05a934d0105003608780cd0d92010c00286d3011a032c060804f0df23b0416c87d3001a17a4003808b0f6612cc9a680ba801b02b4066810f00361b4c02c925d25e10016046810f0196022416a80f3001a031c07c832f128e001407d957b02460f6207cc00d018e043c07e80630d2603e400284ab095255ec091804907b103f6065808905aa023430e812d0f6103e600680c700c603ea006c12d021e022406582d5011a0034079c04306621d9c064400d821e0404006808b0112023407c80f30df2030207cc6cb01960b5425784b1019a160c368830901821f4c76c80c881e7032c36f85010d960b542f5878b263e503448f87d30f6a4e0c36a861d065e1bc403d83d707064fcc060400d8196022436582d5011a19942f586f7096a0034a0686d1025a220a000c0ef0001020e78b80ba80bb1b0c363805c802b491400a405780ba090404189af00d9005607980fd01f205ec00a404b827e055c084940929c2555a00cc057009604344d7801881a305dc0684107828615ac0b2805f86f21b4c08d84bd27d2008417f84fd00be4fc417486b50a86007c08840db8a0a41943aa90b6809f013c098401d8e420072056c149018100e61a3822b0d261b9c11284c0803b041c01b80da800300e4000801d015905ee00e81b482f300740dd400f803a003a08ec01d0239013e00e804e81eb007407a4101803a040207dc01d01f5005e00e8016815700740554177803a08b20b6c01d04f9059e00e824282cb00741a44005803a0012006c01d0019057e00e8424806700740194157803a067a0a8c01d02cd053e00e87f6829700746054149803a0d3a0a3c01d06f5050e00e8176827700744f7400b803a002a09ac01d0efd04c600e8334825b0074199412b803a4d5a092c01d08d1048600e8326822700741924111803a16f2087c01d0645043600e8cd6821700746164109803a0e92083c01d17b503fe00e8c1481fb007469b40f9803a3012079c01d18f503be00e85b481cf00742dc40e3803a16ea06dc01d1a05035e00e8ca281a3007464140cf803a3832066c01d05e5032e00e82d08193007416040c7803a03f2060c01d054902ee00e829c816b007414a408d803a0a32045c01d0505022600e826e810700746a2406d803a304202ec01d1911015e00e8c72809b00746f6404b803a34b2020c01d1bc1006600e8bfc801341142f190108003006400486d10a82)) (q (ReplayFast.packedGroup 6 0xf2c1a3800900a605c43d181fd03560b3c01a812c8017000402c86670afa002402983d52afe0d5c005800900060f54007957f000e000400280590cce15f40298671004e505c8c3805702da08f406840078002000c002803900b215f408483d502ae45042f185d1243e488c003804a800b00340028003068e002402983190076130c00886250dce1b8c29083b900fa2cb4062818080230034004803b000201643338053017a001409f856b00061a4cada8011067a5384084957f0856055ca0b893d0bc6278c02b40119e7a053a006c005001200ec00686932b6a006c008956b029d00460048003068e0154099813f02220cf407683cb038100360048003068e0d1402a8005026604fc02983190dc601dc042800d02220cf407684ab07960514023400d826604fc51784ab016e04240bc40058012000c0cc8059001a0c640028693002215ac00183470012014c0008013006a08dc12384a10ad6025c333801900ae4db405089b28027199c096800a800b0d1c0298077010a069c05180048023000c00480110c52189437386e3007606642d2886900f90046ada80d3007500360018009001a003e0038054801b00341ba83570012014c00080590cce15ac005c85f10f2202c333800b002a015a006c00307960644004803b0b4a02e410680d9145d000e00480530006003400783d90052004c00880050de10046003803b000a16a40ea400f843a003a006c003001a004c007c19d01d5003610e80030052002402980052b6a2b94a3c803a8007002402983190002003c00181b70c5218941ec802907ae05c4072800711361b840a98159082a0424acc81b3001a00440fc817c8023082415d81a8801b15f402c40038de2005c00786f12b6a2b942b080090d2604141ec802907ae003405985451086054c9368075000203a402996150cfe01cc05281b30352092c1ff825b03f2000c0c6400d86ae0024349800101d212840298eb70cbe217c02c887324ce00340a5400f8012003c52094c30c4a056c28f81d4801f003c3788011002f001c215807907b10046007869300121bc4a4580b315ca56d42c58053074e0004082807529ca15141ec802907ae04dc1ab802d1c0201cc0d9961d04b63a4c07488d515de132c35e80c325b6016408e8057019e187c0c3400f80a60c640db800f0022539440c84c113ba0f9c1874011801e06dc1ec80290632001c26086450de6008c189400f836e0f5c1ec800f000e3a241018108801f06dc1eb805300120004014800f005a04240d982031c0200442bd800a802356640db83d906ae014c35e80290c56092c265861d074e2354577826710be030c78492db10f6002c02b83f12615003e0db83d700e606dc26080090c5215140a983d7000206cc102959900b215f4037400980a60c643688009016614ec03d800f002e00841eb8091002239fc1d680e505d203bc10284150e8a1662008c0110c561b4401086ea8023128400b80090a76008404881b3001e150c1d3800104a6004412d80bf0956037402c857d003e4f3c09d8fd5208e46bc8ed875323dd007e1d380210122007c000857d11aa003c004853b0da2106479b8667002e01ec1ba81b30a86014c18c80ef08ee0ba457784452b6a3c2410b861d27f61e0402e805704ce1ce41f78e9a8043007c00b800f001214ec03d854301660d14373803900920f2c01f95b5095603dc17480ee803f005c00780090a7601ec05986d100a60c6400083d507b21b9c01c804900c2591cada9315095606c40d6805905d204ec27684e5037e04ac2be81ae802f042400b869300120c64368836f027e14ec03d80b307ae0d14024803f095605e200bc0090a7601ec373801381020f5a007c0090a76003c18c86d106de160c03d814f00f606440848168801f004c520800f000201643338009026a160c2b5853b00f6150c368805306320e9c05382ad1672005c31586e700ee2e241ec802907ae05bc70d8191070604ec10494d51022015c08580510042035a00bc1350da20c64156800f001213a42c1853b00f6150c05980530d264f44030834500920c1c0e4803f095603dc09d83cb0061004e09a80090a7602cc368805306320ab420a82c91c61003e2c180090a76150c05986d100a60c64077815b08ee1054004853b00f613ac2c180e701de003c0c881350da20c64000801301620ab2009c3a702b615ac29d807b09d6003c46a83570cfe06cc2c580590cce160c2a1853300a60f2c102814116ca380425084ab04a601dc12f805d00ae1c3443d887310fa1ea4933872f0296179c012844903125712007c1cb01660f541ec81750dce0124255824480131b4402983190f66002410e8017026a003c0318e7b169a004c0d183d5003e16bc1018114803f018c314805306321b4409a8e7b0f660b1c00f8412801f005c004821d001e014c0178a2f003e04ec01584f10346062c0d0822901b20724593959d006304b4150402b801208740178a2f002e007ca3b800f027604d40d986d1099a014c009802b1e56327c06c80f700620f2c12381a703ea04b406d4031843a0f643788191093a5094104401f843a28bc0b780df0382016c02481a302c20f5c00f809e805f005c09a8009043a003c36880ef005e00c400981190342572411540318d26014c18c8b4c805f08740e084ab0952068c02d804902c2080c1eb40178012) (ReplayFast.packedGroup 2 0x801d00060d141a3805300020014112821d036e0f3c1e8813d045602a409384a90872055c99993a300b215f4003819b02fe505c096829e800f485c91291a300ca182c07f40058006002402980050072001c00583cb001a0184107400d8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30302 : (runProg 6 (evenMask 217) (s30302,get4 s30302 0) p30302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h63 h64 h78 h87 h88 h91 h93 h102 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30302 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z6934 u88 88),(R u1 Z9 1)⟩,⟨Z749,(R Z4568 u114 114),Z7745,Z749⟩,⟨Z1765,(R (R Z5279 u87 87) u114 114),Z1765,Z1765⟩,⟨Z2585,(R Z5810 u63 63),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3881,Z7185,(R u1 Z186 1)⟩,⟨Z1023,Z4943,Z1023,Z1023⟩,⟨Z1998,Z5395,Z1998,Z1998⟩,⟨(R u117 Z2843 117),Z6126,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R Z4220 u87 87),Z7398,Z436⟩,⟨Z1326,(R (R Z5067 u87 87) u114 114),Z1326,Z1326⟩,⟨Z2189,(R Z5519 u93 93),Z2189,Z2189⟩,⟨Z3158,(R Z6404 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4400 u93 93) u114 114),Z7534,(R u78 Z680 78)⟩,⟨(R Z1548 u93 93),(R Z5166 u114 114),(R Z1548 u93 93),(R Z1548 u93 93)⟩,⟨Z2380,(R Z5631 u63 63),Z2380,Z2380⟩,⟨Z3471,Z6622,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z6967,(R u65 Z29 65)⟩,⟨Z792,(R Z4628 u114 114),Z7788,Z792⟩,⟨(R u4 Z1827 4),(R Z5317 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z5962,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z262 78),(R Z4097 u114 114),Z7223,(R u78 Z262 78)⟩,⟨Z1110,(R Z4969 u93 93),Z1110,Z1110⟩,⟨Z2030,(R (R Z5429 u91 91) u93 93),Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z6202,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z512,Z4261,(R Z7426 u88 88),Z512⟩,⟨Z1349,(R Z5089 u91 91),Z1349,Z1349⟩,⟨Z2222,(R (R Z5541 u63 63) u93 93),Z2222,Z2222⟩,⟨(R u64 (R u48 Z3280 48) 64),(R Z6450 u88 88),(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4429,Z7597,(R u78 Z696 78)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5200 u87 87),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2438,(R Z5670 u102 102),Z2438,Z2438⟩,⟨Z3538,Z6721,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3783,Z7023,(R u4 (R u1 Z90 1) 4)⟩,⟨Z895,(R Z4706 u63 63),Z895,Z895⟩,⟨(R u68 Z1863 68),(R (R Z5339 u63 63) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6030,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4138,Z7267,(R u4 Z335 4)⟩,⟨Z1153,(R Z4994 u102 102),Z1153,Z1153⟩,⟨(R u121 Z2119 121),(R (R Z5452 u91 91) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2946,(R Z6304 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R Z4309 u63 63),Z7457,(R u4 Z557 4)⟩,⟨(R u124 Z1435 124),(R Z5115 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2282 124),(R (R Z5572 u93 93) u114 114),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3373,(R Z6484 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z712,Z4464,(R Z7649 u88 88),Z712⟩,⟨(R u64 Z1622 64),(R (R Z5226 u87 87) u93 93),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2456 48),(R (R Z5707 u63 63) u102 102),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3577,Z6831,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R Z7114 u88 88),(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R (R Z4923 u87 87) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1933,Z5363,Z1933,Z1933⟩,⟨(R u53 Z2758 53),Z6070,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z384 u88 88),Z4182,Z7303,(R Z384 u88 88)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5023 u114 114),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2163,(R (R Z5482 u91 91) u114 114),Z2163,Z2163⟩,⟨(R u124 Z3092 124),Z6340,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z595,(R Z4362 u91 91),Z7490,Z595⟩,⟨Z1507,(R (R Z5137 u63 63) u102 102),Z1507,Z1507⟩,⟨Z2342,Z5603,Z2342,Z2342⟩,⟨Z3420,Z6550,Z3420,Z3420⟩⟩,⟨⟨Z730,(R (R Z4509 u63 63) u102 102),Z7691,Z730⟩,⟨(R u65 Z1692 65),(R (R Z5249 u87 87) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2472 48),(R Z5760 u63 63),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3621,Z6908,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,Z6938,(R u1 Z15 1)⟩,⟨Z753,Z4584,Z7754,Z753⟩,⟨Z1787,(R Z5290 u87 87),Z1787,Z1787⟩,⟨Z2622,(R (R Z5827 u63 63) u114 114),Z2622,Z2622⟩⟩,⟨⟨(R u65 Z208 65),Z4052,Z7192,(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),(R Z4951 u63 63),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2004,(R (R Z5407 u63 63) u114 114),Z2004,Z2004⟩,⟨(R u120 Z2897 120),Z6140,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4232 u87 87) u114 114),Z7406,(R Z461 u14 14)⟩,⟨Z1331,(R Z5073 u91 91),Z1331,Z1331⟩,⟨Z2196,(R (R Z5523 u93 93) u102 102),Z2196,Z2196⟩,⟨(R u64 Z3173 64),Z6412,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4414 u93 93),Z7561,(R u78 Z684 78)⟩,⟨Z1556,(R Z5178 u114 114),Z1556,Z1556⟩,⟨(R (R Z2395 u102 102) u112 112),Z5645,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3481,Z6644,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R Z6979 u88 88),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4644,Z7805,(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R Z5322 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z5980,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z289,Z4116,Z7243,Z289⟩,⟨(R Z1125 u88 88),(R Z4974 u93 93),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u120 Z2062 120),(R Z5434 u91 91),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2929 57),Z6224,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z526,(R Z4266 u102 102),Z7434,Z526⟩,⟨Z1363,(R Z5100 u91 91),Z1363,Z1363⟩,⟨(R Z2236 u123 123),(R Z5546 u93 93),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3323,(R Z6458 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),Z4434,Z7619,(R u78 Z700 78)⟩,⟨(R u64 Z1610 64),(R (R (R Z5208 u87 87) u91 91) u93 93),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2442,(R Z5675 u102 102),Z2442,Z2442⟩,⟨Z3543,Z6779,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,Z7032,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z915 u114 114),(R Z4732 u63 63),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u53 Z1879 53),Z5343,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z6038,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4146,Z7278,(R u4 Z345 4)⟩,⟨Z1193,(R (R Z5001 u63 63) u102 102),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R (R Z5458 u91 91) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),Z6312,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4316 u91 91) u93 93),Z7464,(R u4 Z564 4)⟩,⟨(R Z1441 u91 91),Z5119,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2296,(R (R Z5580 u63 63) u93 93),Z2296,Z2296⟩,⟨Z3380,Z6500,Z3380,Z3380⟩⟩,⟨⟨Z716,(R Z4468 u63 63),(R Z7657 u88 88),Z716⟩,⟨(R u64 Z1626 64),(R (R Z5233 u87 87) u93 93),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z5723,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3583,Z6845,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,Z7165,(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R Z4928 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R Z5372 u63 63),Z1942,Z1942⟩,⟨(R u53 Z2762 53),Z6078,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4190 u87 87),Z7353,(R u1 Z396 1)⟩,⟨Z1302,(R Z5035 u63 63),Z1302,Z1302⟩,⟨Z2173,(R (R Z5497 u91 91) u114 114),Z2173,Z2173⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z6354 u88 88),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z619,(R (R Z4368 u63 63) u91 91),Z7495,Z619⟩,⟨Z1515,Z5146,Z1515,Z1515⟩,⟨Z2347,Z5609,Z2347,Z2347⟩,⟨Z3427,Z6570,Z3427,Z3427⟩⟩,⟨⟨Z736,Z4516,Z7708,Z736⟩,⟨Z1712,(R (R Z5256 u87 87) u102 102),Z1712,Z1712⟩,⟨Z2507,(R Z5767 u63 63),Z2507,Z2507⟩,⟨Z3644,Z6912,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z6943,(R u65 Z21 65)⟩,⟨Z758,(R Z4588 u63 63),Z7760,Z758⟩,⟨Z1813,(R (R (R Z5302 u63 63) u87 87) u114 114),Z1813,Z1813⟩,⟨Z2639,(R Z5855 u114 114),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),(R Z4064 u91 91),Z7196,(R u65 Z218 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4956 u91 91),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2012,(R (R Z5418 u91 91) u93 93),Z2012,Z2012⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6174,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4248 u87 87),Z7413,(R Z466 u14 14)⟩,⟨Z1337,Z5077,Z1337,Z1337⟩,⟨Z2207,(R (R Z5530 u93 93) u102 102),Z2207,Z2207⟩,⟨(R Z3206 u128 128),Z6422,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4419 u63 63) u93 93),(R Z7574 u88 88),(R u78 Z688 78)⟩,⟨Z1564,(R Z5186 u63 63),Z1564,Z1564⟩,⟨(R u48 Z2405 48),(R Z5654 u102 102),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,Z6674,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,Z6996,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),(R Z4676 u114 114),Z7823,(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R (R Z5328 u93 93) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6000,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z316,(R Z4122 u87 87),Z7251,Z316⟩,⟨Z1132,Z4981,Z1132,Z1132⟩,⟨(R u57 Z2086 57),(R Z5441 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z6262,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4284,Z7444,(R Z543 u91 91)⟩,⟨Z1395,(R Z5104 u93 93),Z1395,Z1395⟩,⟨(R Z2241 u123 123),(R (R Z5553 u93 93) u114 114),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3339,(R Z6466 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z704 78),Z4440,Z7628,(R u78 Z704 78)⟩,⟨Z1614,(R (R Z5214 u87 87) u91 91),Z1614,Z1614⟩,⟨Z2446,(R Z5682 u102 102),Z2446,Z2446⟩,⟨Z3548,Z6790,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,Z7069,(R u4 Z154 4)⟩,⟨Z938,Z4908,Z938,Z938⟩,⟨(R u117 Z1909 117),(R Z5351 u63 63),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z6052,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4154,Z7284,(R u4 Z352 4)⟩,⟨(R Z1208 u56 56),Z5007,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2145,(R Z5465 u91 91),Z2145,Z2145⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6320,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4324 u91 91) u102 102),Z7475,(R u68 Z580 68)⟩,⟨Z1471,(R Z5126 u63 63),Z1471,Z1471⟩,⟨Z2313,(R Z5589 u102 102),Z2313,Z2313⟩,⟨Z3386,Z6524,Z3386,Z3386⟩⟩,⟨⟨Z720,(R Z4480 u102 102),(R Z7665 u88 88),Z720⟩,⟨Z1644,(R Z5238 u87 87),Z1644,Z1644⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z5731 u63 63),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3591,Z6871,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,Z7175,(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R Z4935 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,Z5380,Z1949,Z1949⟩,⟨(R u117 Z2788 117),Z6086,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4198 u87 87) u93 93),Z7365,(R u65 Z418 65)⟩,⟨Z1311,(R Z5050 u63 63),Z1311,Z1311⟩,⟨Z2180,(R (R Z5508 u63 63) u91 91),Z2180,Z2180⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6366,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4376 u93 93) u102 102),(R Z7509 u88 88),(R u78 Z627 78)⟩,⟨(R u78 Z1538 78),(R Z5151 u114 114),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u48 Z2351 48),Z5617,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,Z6590,Z3446,Z3446⟩⟩,⟨⟨Z740,(R Z4532 u114 114),Z7728,Z740⟩,⟨Z1726,(R Z5266 u87 87),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5782 u63 63),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3671,Z6923,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,Z6962,(R u65 Z25 65)⟩,⟨(R u78 Z785 78),Z4616,Z7779,(R u78 Z785 78)⟩,⟨Z1817,(R (R Z5313 u91 91) u93 93),Z1817,Z1817⟩,⟨(R Z2661 u123 123),Z5899,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z244,Z4080,Z7205,Z244⟩,⟨Z1090,(R (R Z4965 u63 63) u91 91),Z1090,Z1090⟩,⟨Z2026,(R (R Z5422 u91 91) u93 93),Z2026,Z2026⟩,⟨(R u57 Z2916 57),(R Z6188 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4254 u91 91),Z7420,(R u78 Z479 78)⟩,⟨Z1344,(R Z5082 u114 114),Z1344,Z1344⟩,⟨Z2216,(R Z5534 u93 93),Z2216,Z2216⟩,⟨(R (R Z3258 u123 123) u128 128),Z6434,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4424 u102 102),Z7588,(R u78 Z692 78)⟩,⟨Z1589,(R Z5195 u87 87),Z1589,Z1589⟩,⟨Z2412,(R Z5663 u102 102),Z2412,Z2412⟩,⟨Z3527,Z6692,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3776,Z7006,(R u68 (R u65 Z63 65) 68)⟩,⟨Z873,(R (R Z4690 u63 63) u114 114),Z7837,Z873⟩,⟨(R u68 Z1857 68),(R Z5332 u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6012,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z330 u87 87),Z4128,Z7259,(R Z330 u87 87)⟩,⟨Z1138,(R Z4990 u63 63),Z1138,Z1138⟩,⟨(R u57 Z2102 57),(R (R Z5445 u91 91) u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z6298,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4294,Z7450,(R u4 Z548 4)⟩,⟨(R Z1419 u60 60),(R (R Z5109 u93 93) u114 114),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2266 u60 60),(R (R Z5560 u93 93) u114 114),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3353,(R Z6476 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z708,Z4450,(R Z7641 u88 88),Z708⟩,⟨Z1618,(R (R Z5222 u87 87) u93 93),Z1618,Z1618⟩,⟨(R Z2450 u112 112),(R (R Z5696 u102 102) u114 114),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3568,(R Z6821 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3809,Z7077,(R u68 Z159 68)⟩,⟨(R Z967 u91 91),(R Z4915 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),(R Z5355 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),Z6062,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4168 u114 114),Z7298,(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5015 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,(R Z5473 u91 91),Z2154,Z2154⟩,⟨(R u121 Z2982 121),Z6332,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4346 u91 91) u114 114),Z7481,(R u68 Z587 68)⟩,⟨Z1501,(R Z5130 u102 102),Z1501,Z1501⟩,⟨Z2320,(R (R Z5597 u63 63) u102 102),Z2320,Z2320⟩,⟨Z3413,Z6540,Z3413,Z3413⟩⟩,⟨⟨Z724,(R (R Z4492 u102 102) u114 114),(R Z7678 u88 88),Z724⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5245 u87 87),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z5752 u63 63),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,⟨Z3596,Z6901,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z175,Z3876,Z7181,Z175⟩,⟨(R u68 Z1006 68),Z4939,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1982,Z5388,Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z6112,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4206 u87 87) u102 102),Z7383,(R u65 Z427 65)⟩,⟨Z1317,(R Z5062 u87 87),Z1317,Z1317⟩,⟨Z2185,(R Z5512 u93 93),Z2185,Z2185⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6378,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z638,(R Z4388 u93 93),Z7522,Z638⟩,⟨(R u78 Z1543 78),Z5157,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2359 48),(R Z5624 u63 63),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3465,Z6612,Z3465,Z3465⟩⟩,⟨⟨Z745,(R Z4552 u63 63),Z7736,Z745⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5271 u87 87) u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2573,(R Z5795 u63 63),Z2573,Z2573⟩,⟨Z3677,Z6927,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z6935,(R u1 Z12 1)⟩,⟨Z750,Z4570,Z7746,Z750⟩,⟨Z1770,(R Z5283 u87 87),Z1770,Z1770⟩,⟨Z2618,(R Z5816 u63 63),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z202 65),Z3891,Z7189,(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),Z4944,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2001,(R Z5396 u63 63),Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6130,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,(R Z4222 u87 87),Z7401,Z440⟩,⟨Z1328,(R Z5068 u87 87),Z1328,Z1328⟩,⟨Z2190,(R (R Z5520 u63 63) u93 93),Z2190,Z2190⟩,⟨(R u64 Z3169 64),Z6406,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4402 u93 93),Z7541,(R u78 Z681 78)⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R u78 Z2381 78),(R Z5638 u114 114),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3472,Z6634,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R Z6972 u88 88),(R u65 Z30 65)⟩,⟨(R u78 Z796 78),Z4630,Z7791,(R u78 Z796 78)⟩,⟨(R u4 Z1828 4),(R Z5318 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2692 u56 56) u60 60),Z5966,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4098 u114 114),(R Z7234 u88 88),(R u78 Z268 78)⟩,⟨Z1119,(R Z4970 u93 93),Z1119,Z1119⟩,⟨(R u48 Z2032 48),(R (R (R Z5430 u63 63) u91 91) u93 93),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2926 57),Z6214,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z514,Z4262,(R Z7429 u88 88),Z514⟩,⟨Z1355,(R (R Z5090 u91 91) u102 102),Z1355,Z1355⟩,⟨Z2224,(R Z5542 u93 93),Z2224,Z2224⟩,⟨(R u64 (R (R (R Z3286 u56 56) u60 60) u63 63) 64),(R Z6452 u88 88),(R u64 (R (R (R Z3286 u56 56) u60 60) u63 63) 64),(R u64 (R (R (R Z3286 u56 56) u60 60) u63 63) 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4430,Z7601,(R u78 Z697 78)⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R Z5202 u87 87) u114 114),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2439,(R (R Z5671 u63 63) u102 102),Z2439,Z2439⟩,⟨Z3539,Z6726,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,Z7027,(R u4 (R u1 Z91 1) 4)⟩,⟨Z911,(R Z4708 u63 63),Z911,Z911⟩,⟨(R u68 Z1864 68),(R Z5340 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6032,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4140,Z7268,(R u4 Z339 4)⟩,⟨Z1155,(R (R Z4996 u102 102) u114 114),Z1155,Z1155⟩,⟨(R u121 Z2121 121),(R (R (R Z5453 u63 63) u91 91) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),Z6306,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4310 u63 63),Z7458,(R u4 Z560 4)⟩,⟨(R u124 Z1436 124),Z5116,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2284 124),(R (R Z5575 u93 93) u114 114),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3375,Z6494,Z3375,Z3375⟩⟩,⟨⟨Z713,(R Z4465 u63 63),(R Z7652 u88 88),Z713⟩,⟨Z1623,(R (R Z5227 u87 87) u93 93),Z1623,Z1623⟩,⟨(R u64 (R u48 Z2457 48) 64),Z5709,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3578,Z6833,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,Z7128,(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R (R Z4925 u87 87) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,Z5365,Z1935,Z1935⟩,⟨(R u53 Z2759 53),Z6072,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z4184,Z7304,Z387⟩,⟨Z1288,Z5027,Z1288,Z1288⟩,⟨Z2164,(R Z5486 u91 91),Z2164,Z2164⟩,⟨(R u124 Z3093 124),Z6342,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z599,(R Z4364 u91 91),Z7491,Z599⟩,⟨Z1509,Z5139,Z1509,Z1509⟩,⟨Z2344,Z5606,Z2344,Z2344⟩,⟨Z3422,Z6552,Z3422,Z3422⟩⟩,⟨⟨Z731,(R (R Z4510 u63 63) u102 102),Z7701,Z731⟩,⟨(R u65 Z1694 65),(R (R Z5250 u87 87) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 (R u48 Z2473 48) 64),(R Z5762 u114 114),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3633,Z6909,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z6940,(R u1 Z16 1)⟩,⟨Z754,(R Z4585 u63 63),Z7755,Z754⟩,⟨Z1790,(R (R Z5291 u63 63) u87 87),Z1790,Z1790⟩,⟨Z2623,Z5830,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),(R Z4056 u87 87),Z7193,(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R (R Z4952 u91 91) u93 93),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2005,Z5410,Z2005,Z2005⟩,⟨(R (R u120 Z2906 120) u128 128),Z6150,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4234 u87 87),Z7407,(R Z462 u14 14)⟩,⟨Z1334,(R Z5074 u93 93),Z1334,Z1334⟩,⟨Z2198,(R (R Z5524 u93 93) u102 102),Z2198,Z2198⟩,⟨(R u64 Z3174 64),Z6414,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4416 u93 93),(R Z7567 u88 88),(R u78 Z685 78)⟩,⟨Z1558,(R Z5181 u114 114),Z1558,Z1558⟩,⟨Z2401,(R Z5646 u63 63),Z2401,Z2401⟩,⟨Z3483,Z6654,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z6987,(R u65 Z34 65)⟩,⟨Z833,(R Z4646 u63 63),Z7810,Z833⟩,⟨(R u4 Z1836 4),(R Z5325 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z5982 u88 88),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z301,(R Z4117 u63 63),Z7244,Z301⟩,⟨(R Z1126 u88 88),(R Z4977 u93 93),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u120 Z2066 120),(R Z5435 u91 91),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2931 121),Z6234,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z532,Z4270,Z7439,Z532⟩,⟨Z1364,(R (R Z5101 u63 63) u91 91),Z1364,Z1364⟩,⟨(R Z2238 u123 123),(R Z5549 u93 93),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3331,(R Z6460 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z701 78),Z4436,Z7620,(R u78 Z701 78)⟩,⟨Z1611,(R (R Z5209 u87 87) u91 91),Z1611,Z1611⟩,⟨Z2443,(R Z5678 u102 102),Z2443,Z2443⟩,⟨Z3545,(R Z6781 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,Z7038,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z916 u114 114),(R Z4904 u87 87),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u53 Z1881 53),Z5344,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2742 117),Z6042,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4148,Z7279,(R u4 Z346 4)⟩,⟨Z1203,Z5002,Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5459 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),Z6314,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4318 u91 91),Z7469,(R u4 Z566 4)⟩,⟨Z1450,(R Z5121 u114 114),Z1450,Z1450⟩,⟨Z2299,(R (R Z5586 u63 63) u93 93),Z2299,Z2299⟩,⟨Z3382,Z6502,Z3382,Z3382⟩⟩,⟨⟨Z717,(R Z4472 u102 102),(R Z7660 u88 88),Z717⟩,⟨Z1633,(R (R (R Z5234 u63 63) u87 87) u93 93),Z1633,Z1633⟩,⟨(R u48 Z2461 48),(R Z5724 u63 63),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3585,Z6851,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,Z7167,(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R Z4929 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,Z5373,Z1945,Z1945⟩,⟨(R u53 Z2763 53),Z6082,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4192 u87 87),Z7358,(R u1 Z398 1)⟩,⟨Z1305,(R Z5042 u114 114),Z1305,Z1305⟩,⟨Z2175,(R (R (R Z5498 u63 63) u91 91) u114 114),Z2175,Z2175⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z6358,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4370 u93 93),Z7498,(R Z620 u14 14)⟩,⟨Z1518,(R Z5147 u63 63),Z1518,Z1518⟩,⟨Z2348,(R Z5611 u114 114),Z2348,Z2348⟩,⟨Z3428,Z6582,Z3428,Z3428⟩⟩,⟨⟨Z737,Z4520,Z7719,Z737⟩,⟨Z1718,(R (R (R Z5257 u63 63) u87 87) u102 102),Z1718,Z1718⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5774 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3645,Z6913,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z6947 u88 88),(R u65 Z22 65)⟩,⟨(R u48 Z765 48),Z4592,Z7763,(R u48 Z765 48)⟩,⟨Z1814,(R Z5305 u87 87),Z1814,Z1814⟩,⟨Z2649,(R (R Z5856 u63 63) u114 114),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),(R Z4068 u93 93),Z7197,(R u65 Z219 65)⟩,⟨Z1076,(R Z4958 u91 91),Z1076,Z1076⟩,⟨Z2021,(R (R (R Z5419 u91 91) u93 93) u102 102),Z2021,Z2021⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6182,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4250 u63 63) u87 87),Z7417,(R u78 Z472 78)⟩,⟨Z1338,Z5078,Z1338,Z1338⟩,⟨Z2210,(R (R (R Z5531 u63 63) u93 93) u102 102),Z2210,Z2210⟩,⟨(R Z3207 u128 128),Z6430,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4420 u63 63) u93 93),(R Z7576 u88 88),(R u78 Z689 78)⟩,⟨Z1565,(R Z5192 u63 63),Z1565,Z1565⟩,⟨(R u48 Z2406 48),(R Z5658 u102 102),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,Z6676,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,Z6997,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),(R Z4685 u114 114),Z7827,(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z5329 u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6002,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z322,(R Z4124 u87 87),Z7252,Z322⟩,⟨Z1134,Z4982,Z1134,Z1134⟩,⟨(R u57 Z2089 57),(R (R Z5442 u63 63) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),Z6278,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4289 u114 114),Z7447,(R Z544 u91 91)⟩,⟨Z1396,(R Z5105 u93 93),Z1396,Z1396⟩,⟨Z2242,(R Z5554 u93 93),Z2242,Z2242⟩,⟨Z3341,(R Z6468 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z4445 u114 114),(R Z7633 u88 88),Z705⟩,⟨(R u64 Z1615 64),(R (R Z5217 u87 87) u91 91),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2447,(R Z5685 u102 102),Z2447,Z2447⟩,⟨Z3550,Z6796,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,Z7071,(R u4 Z156 4)⟩,⟨Z942,(R Z4909 u102 102),Z942,Z942⟩,⟨(R u117 Z1911 117),(R Z5352 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),(R Z6054 u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4158,Z7287,(R u4 Z353 4)⟩,⟨Z1235,Z5010,Z1235,Z1235⟩,⟨Z2147,(R (R Z5467 u91 91) u114 114),Z2147,Z2147⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6322,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4330 u91 91),Z7476,(R u68 Z581 68)⟩,⟨Z1472,(R Z5127 u102 102),Z1472,Z1472⟩,⟨Z2316,(R Z5590 u102 102),Z2316,Z2316⟩,⟨Z3388,Z6526,Z3388,Z3388⟩⟩,⟨⟨Z721,(R Z4482 u102 102),(R Z7669 u88 88),Z721⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5239 u87 87),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u48 Z2465 48),(R Z5738 u114 114),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3593,Z6875,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,Z7178,(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R (R Z4936 u63 63) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1950,(R Z5381 u63 63),Z1950,Z1950⟩,⟨Z2806,Z6088,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4200 u87 87) u93 93),Z7366,(R u65 Z421 65)⟩,⟨Z1313,(R Z5056 u63 63),Z1313,Z1313⟩,⟨Z2181,(R (R Z5509 u93 93) u102 102),Z2181,Z2181⟩,⟨Z3105,Z6368,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z629 78),(R Z4380 u93 93),Z7512,(R u78 Z629 78)⟩,⟨Z1539,Z5152,Z1539,Z1539⟩,⟨Z2353,(R Z5619 u114 114),Z2353,Z2353⟩,⟨Z3462,Z6602,Z3462,Z3462⟩⟩,⟨⟨Z741,Z4536,Z7733,Z741⟩,⟨Z1729,(R (R Z5267 u63 63) u87 87),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5788 u63 63),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3672,Z6924,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,Z6964,(R u65 Z26 65)⟩,⟨(R u78 Z786 78),(R Z4618 u63 63),Z7782,(R u78 Z786 78)⟩,⟨Z1818,(R Z5314 u91 91),Z1818,Z1818⟩,⟨(R Z2665 u123 123),Z5954,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z249 u14 14),Z4084,Z7211,(R Z249 u14 14)⟩,⟨Z1093,(R Z4966 u93 93),Z1093,Z1093⟩,⟨Z2027,(R (R Z5423 u91 91) u93 93),Z2027,Z2027⟩,⟨(R u57 Z2917 57),Z6194,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4256 u91 91),(R Z7423 u88 88),(R u78 Z485 78)⟩,⟨Z1346,Z5086,Z1346,Z1346⟩,⟨Z2217,(R (R Z5536 u93 93) u114 114),Z2217,Z2217⟩,⟨(R (R Z3259 u123 123) u128 128),Z6436,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4425,Z7589,(R u78 Z693 78)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R Z5196 u87 87) u102 102),(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R (R Z1600 u87 87) u91 91) u93 93)⟩,⟨Z2414,(R Z5664 u102 102),Z2414,Z2414⟩,⟨Z3530,Z6716,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,Z7011,(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R (R Z4692 u63 63) u114 114),Z7843,Z879⟩,⟨(R u68 Z1859 68),(R (R Z5334 u93 93) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6014,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4130 u91 91),Z7260,(R Z332 u87 87)⟩,⟨Z1146,(R Z4991 u102 102),Z1146,Z1146⟩,⟨(R u121 Z2112 121),(R (R Z5446 u91 91) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2943 121),Z6299,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4305,Z7453,(R u4 Z551 4)⟩,⟨(R Z1420 u60 60),(R Z5110 u93 93),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u124 Z2271 124),(R Z5561 u93 93),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3355,(R Z6478 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z709,Z4452,(R Z7643 u88 88),Z709⟩,⟨(R u64 Z1619 64),(R (R (R Z5223 u87 87) u93 93) u102 102),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2451 u112 112),(R (R (R Z5697 u63 63) u102 102) u114 114),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3570,(R Z6823 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,Z7078,(R u68 Z160 68)⟩,⟨(R (R Z968 u87 87) u91 91),Z4919,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1919 u102 102),(R (R Z5357 u102 102) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2751 117),Z6064,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4170,Z7299,(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),Z5016,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,(R (R Z5475 u91 91) u114 114),Z2157,Z2157⟩,⟨(R u57 Z3013 57),Z6334,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4348 u91 91) u114 114),Z7483,(R u68 Z589 68)⟩,⟨Z1502,(R (R Z5132 u102 102) u114 114),Z1502,Z1502⟩,⟨Z2321,Z5599,Z2321,Z2321⟩,⟨Z3415,Z6542,Z3415,Z3415⟩⟩,⟨⟨Z725,(R Z4496 u102 102),(R Z7682 u88 88),Z725⟩,⟨(R u1 Z1663 1),(R (R Z5246 u63 63) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2469 48),Z5753,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3601,Z6902,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3877,Z7182,(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R Z4940 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,(R Z5389 u63 63),Z1984,Z1984⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6114,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4208 u87 87) u102 102),Z7385,(R u65 Z428 65)⟩,⟨Z1319,(R Z5063 u87 87),Z1319,Z1319⟩,⟨Z2186,(R Z5513 u93 93),Z2186,Z2186⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6382,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z640,(R Z4392 u93 93),Z7523,Z640⟩,⟨Z1544,(R Z5159 u114 114),Z1544,Z1544⟩,⟨(R u48 Z2360 48),(R Z5626 u114 114),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3467,Z6614,Z3467,Z3467⟩⟩,⟨⟨Z746,Z4556,Z7737,Z746⟩,⟨(R Z1762 u114 114),(R Z5275 u87 87),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2576,(R Z5805 u114 114),Z2576,Z2576⟩,⟨Z3680,Z6928,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3688,Z6936,(R u1 Z13 1)⟩,⟨Z751,Z4572,Z7749,Z751⟩,⟨Z1773,(R (R Z5284 u63 63) u87 87),Z1773,Z1773⟩,⟨Z2620,(R Z5823 u114 114),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z206 65),(R Z3915 u91 91),(R Z7190 u88 88),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),(R Z4946 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2002,(R Z5403 u114 114),Z2002,Z2002⟩,⟨(R u117 Z2846 117),Z6132,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z450,(R Z4224 u87 87),Z7402,Z450⟩,⟨Z1329,(R Z5071 u87 87),Z1329,Z1329⟩,⟨Z2194,(R (R Z5521 u93 93) u102 102),Z2194,Z2194⟩,⟨(R u64 Z3170 64),Z6408,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4404 u93 93),Z7542,(R u78 Z682 78)⟩,⟨Z1554,Z5170,Z1554,Z1554⟩,⟨(R u78 Z2384 78),(R Z5641 u114 114),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3473,Z6638,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z6977 u88 88),(R u65 Z31 65)⟩,⟨(R u78 Z798 78),Z4632,Z7792,(R u78 Z798 78)⟩,⟨(R u4 Z1831 4),(R Z5319 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z5970,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4100 u114 114),(R Z7235 u88 88),(R Z277 u102 102)⟩,⟨Z1122,(R Z4971 u93 93),Z1122,Z1122⟩,⟨(R u48 Z2035 48),(R (R Z5431 u91 91) u102 102),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2927 57),Z6218,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z515,Z4263,(R Z7430 u88 88),Z515⟩,⟨Z1358,(R Z5091 u91 91),Z1358,Z1358⟩,⟨Z2226,(R Z5543 u93 93),Z2226,Z2226⟩,⟨Z3317,(R Z6454 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z698 78),Z4432,Z7608,(R u78 Z698 78)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u93 93),(R Z5206 u87 87),(R (R (R Z1605 u87 87) u91 91) u93 93),(R (R (R Z1605 u87 87) u91 91) u93 93)⟩,⟨Z2440,(R Z5672 u102 102),Z2440,Z2440⟩,⟨Z3540,Z6733,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,Z7028,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z913 u114 114),(R Z4730 u63 63),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1871,Z5341,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6034,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4142 u102 102),Z7272,(R u4 Z340 4)⟩,⟨Z1184,(R Z4997 u102 102),Z1184,Z1184⟩,⟨(R u121 Z2123 121),(R Z5455 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),Z6308,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4312 u63 63),Z7459,(R u4 Z561 4)⟩,⟨(R u124 Z1438 124),Z5117,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2290 u112 112),(R (R (R Z5576 u63 63) u93 93) u114 114),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3376,Z6496,Z3376,Z3376⟩⟩,⟨⟨Z714,(R Z4466 u63 63),(R Z7655 u88 88),Z714⟩,⟨(R u64 Z1624 64),(R (R (R Z5229 u87 87) u93 93) u114 114),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2458 48),Z5715,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3579,Z6835,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,Z7134,(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R Z4926 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z5367 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z6074,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4186 u63 63),Z7316,(R u1 Z389 1)⟩,⟨Z1299,(R Z5028 u63 63),Z1299,Z1299⟩,⟨Z2166,(R (R Z5487 u63 63) u91 91),Z2166,Z2166⟩,⟨(R u124 Z3094 124),Z6350,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z615,(R (R Z4366 u63 63) u91 91),Z7492,Z615⟩,⟨Z1511,(R Z5142 u114 114),Z1511,Z1511⟩,⟨Z2345,(R Z5607 u63 63),Z2345,Z2345⟩,⟨Z3424,Z6554,Z3424,Z3424⟩⟩,⟨⟨Z732,(R (R Z4511 u63 63) u102 102),Z7702,Z732⟩,⟨(R u65 Z1698 65),(R (R (R Z5252 u87 87) u102 102) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z5763,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3641,Z6910,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z6941,(R u1 Z18 1)⟩,⟨Z755,(R Z4586 u63 63),Z7756,Z755⟩,⟨Z1802,(R (R Z5298 u87 87) u114 114),Z1802,Z1802⟩,⟨Z2634,(R Z5831 u63 63),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z4058,Z7194,(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R (R Z4954 u91 91) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,(R Z5411 u63 63),Z2008,Z2008⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6154,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z464,(R Z4236 u87 87),(R Z7411 u88 88),Z464⟩,⟨Z1335,Z5075,Z1335,Z1335⟩,⟨Z2204,(R (R (R Z5526 u93 93) u102 102) u114 114),Z2204,Z2204⟩,⟨Z3183,Z6416,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4417 u63 63) u93 93),(R Z7568 u88 88),(R u78 Z686 78)⟩,⟨Z1559,(R (R Z5182 u63 63) u114 114),Z1559,Z1559⟩,⟨(R u48 Z2402 48),(R Z5652 u63 63),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,Z6658,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z6992,Z35⟩,⟨(R u65 Z840 65),(R Z4648 u63 63),Z7812,(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R (R Z5326 u63 63) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z5990,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z302,(R Z4118 u63 63),Z7248,Z302⟩,⟨Z1127,(R (R Z4978 u63 63) u93 93),Z1127,Z1127⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5437 u91 91) u114 114),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2932 121),(R Z6246 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4272,Z7440,(R Z540 u91 91)⟩,⟨Z1367,(R Z5102 u93 93),Z1367,Z1367⟩,⟨(R Z2239 u123 123),(R (R Z5550 u63 63) u93 93),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3335,(R Z6462 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z702 78),Z4437,Z7623,(R u78 Z702 78)⟩,⟨Z1612,(R (R (R Z5210 u87 87) u91 91) u102 102),Z1612,Z1612⟩,⟨Z2444,(R (R Z5679 u63 63) u102 102),Z2444,Z2444⟩,⟨Z3546,Z6785,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,Z7042,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,Z4905,Z917,Z917⟩,⟨(R u53 Z1885 53),(R Z5346 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6044,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4150,Z7280,(R u4 Z347 4)⟩,⟨(R Z1205 u56 56),Z5004,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,(R Z5462 u91 91),Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z6316,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4320 u91 91),Z7470,(R u68 Z574 68)⟩,⟨Z1469,Z5122,Z1469,Z1469⟩,⟨Z2308,(R Z5587 u102 102),Z2308,Z2308⟩,⟨Z3384,Z6518,Z3384,Z3384⟩⟩,⟨⟨Z718,(R Z4474 u102 102),(R Z7661 u88 88),Z718⟩,⟨Z1635,(R (R Z5235 u87 87) u102 102),Z1635,Z1635⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z5726 u114 114),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3586,Z6858,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,Z7168,(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R (R Z4931 u87 87) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1946,Z5374,Z1946,Z1946⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6084,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4194 u87 87) u91 91),Z7359,(R u1 Z402 1)⟩,⟨Z1309,(R Z5045 u114 114),Z1309,Z1309⟩,⟨Z2177,(R Z5501 u91 91),Z2177,Z2177⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z6362,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4372 u93 93),(R Z7501 u88 88),(R Z621 u14 14)⟩,⟨(R Z1526 u14 14),Z5148,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u48 Z2349 48),Z5615,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3441,Z6584,Z3441,Z3441⟩⟩,⟨⟨Z738,Z4524,Z7720,Z738⟩,⟨Z1720,(R Z5260 u87 87),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5778 u63 63) u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3647,Z6914,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,Z6949,(R u65 Z23 65)⟩,⟨(R u48 Z768 48),(R Z4600 u114 114),Z7766,(R u48 Z768 48)⟩,⟨Z1815,(R (R Z5306 u63 63) u87 87),Z1815,Z1815⟩,⟨Z2658,(R (R Z5862 u63 63) u114 114),Z2658,Z2658⟩⟩,⟨⟨Z225,Z4072,Z7198,Z225⟩,⟨Z1087,(R (R Z4960 u91 91) u114 114),Z1087,Z1087⟩,⟨Z2024,(R (R Z5420 u91 91) u93 93),Z2024,Z2024⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6184,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4252 u63 63) u87 87),Z7418,(R u78 Z473 78)⟩,⟨Z1339,Z5079,Z1339,Z1339⟩,⟨Z2212,(R Z5532 u93 93),Z2212,Z2212⟩,⟨(R Z3208 u128 128),Z6431,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4421 u102 102),Z7578,(R u78 Z690 78)⟩,⟨Z1567,(R (R Z5193 u87 87) u91 91),Z1567,Z1567⟩,⟨(R u48 Z2408 48),(R Z5661 u102 102),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,Z6678,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,Z7004,(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R Z4686 u114 114),Z7833,Z859⟩,⟨(R u68 Z1853 68),(R Z5330 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6006,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z328 u87 87),Z4126,Z7253,(R Z328 u87 87)⟩,⟨Z1135,Z4983,Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R (R Z5443 u91 91) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6294,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4290 u114 114),Z7448,(R Z545 u91 91)⟩,⟨Z1397,(R Z5106 u93 93),Z1397,Z1397⟩,⟨(R u48 Z2243 48),(R Z5557 u93 93),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,(R Z6470 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z706,(R Z4446 u114 114),(R Z7639 u88 88),Z706⟩,⟨(R u64 Z1616 64),(R (R Z5220 u87 87) u91 91),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2448 u112 112),(R (R Z5686 u63 63) u102 102),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3563,Z6803,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,Z7074,(R u4 Z157 4)⟩,⟨(R (R Z964 u87 87) u91 91),Z4911,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1913 117),(R Z5353 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R Z6056 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4165 u114 114),Z7288,(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5011 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,(R Z5471 u91 91),Z2149,Z2149⟩,⟨(R u121 Z2978 121),Z6326,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4332 u91 91),Z7479,(R u68 Z583 68)⟩,⟨Z1473,(R Z5128 u102 102),Z1473,Z1473⟩,⟨Z2318,(R (R Z5592 u102 102) u114 114),Z2318,Z2318⟩,⟨Z3390,Z6534,Z3390,Z3390⟩⟩,⟨⟨Z722,(R Z4484 u102 102),(R Z7671 u88 88),Z722⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5241 u87 87) u114 114),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u64 (R u48 Z2466 48) 64),(R (R Z5742 u63 63) u114 114),(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3594,Z6878,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3874,Z7179,(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R Z4937 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z5382,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z6092,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4202 u87 87),Z7367,(R u65 Z422 65)⟩,⟨Z1315,(R Z5057 u87 87),Z1315,Z1315⟩,⟨Z2183,(R Z5510 u93 93),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6370,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4382 u93 93),Z7515,(R u78 Z632 78)⟩,⟨(R u78 Z1540 78),Z5155,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2354,Z5620,Z2354,Z2354⟩,⟨Z3463,Z6606,Z3463,Z3463⟩⟩,⟨⟨Z743,Z4548,Z7734,Z743⟩,⟨Z1734,(R Z5268 u87 87),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5790 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3674,Z6925,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,Z6965,(R u65 Z27 65)⟩,⟨(R u78 Z787 78),(R Z4620 u63 63),Z7784,(R u78 Z787 78)⟩,⟨(R u4 Z1822 4),(R (R Z5315 u91 91) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z5956,Z2666,Z2666⟩⟩,⟨⟨(R Z250 u14 14),Z4088,Z7217,(R Z250 u14 14)⟩,⟨Z1098,(R (R Z4967 u93 93) u102 102),Z1098,Z1098⟩,⟨Z2028,(R (R (R Z5425 u91 91) u93 93) u114 114),Z2028,Z2028⟩,⟨(R u57 Z2918 57),Z6196,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z490,(R Z4258 u93 93),(R Z7424 u88 88),Z490⟩,⟨Z1347,(R Z5087 u63 63),Z1347,Z1347⟩,⟨Z2219,(R Z5537 u93 93),Z2219,Z2219⟩,⟨(R (R Z3260 u123 123) u128 128),Z6440,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),Z4426,Z7591,(R u78 Z694 78)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u93 93),(R Z5197 u87 87),(R (R (R Z1601 u87 87) u91 91) u93 93),(R (R (R Z1601 u87 87) u91 91) u93 93)⟩,⟨Z2416,(R (R Z5666 u102 102) u114 114),Z2416,Z2416⟩,⟨Z3531,Z6717,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,Z7012,(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,Z4702,Z7844,Z882⟩,⟨(R u68 Z1860 68),(R Z5335 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6018,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4134 u93 93),Z7261,(R Z333 u87 87)⟩,⟨Z1147,(R Z4992 u102 102),Z1147,Z1147⟩,⟨(R u121 Z2115 121),(R (R (R Z5448 u91 91) u102 102) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2944 121),Z6300,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4306,Z7455,(R u4 Z554 4)⟩,⟨Z1431,(R Z5113 u93 93),Z1431,Z1431⟩,⟨(R u124 Z2276 124),(R Z5564 u93 93),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3357,(R Z6480 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z710,Z4461,(R Z7646 u88 88),Z710⟩,⟨Z1620,(R (R Z5224 u87 87) u93 93),Z1620,Z1620⟩,⟨(R Z2452 u112 112),(R Z5700 u102 102),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3574,(R Z6825 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,Z7079,(R u68 Z161 68)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4920 u63 63),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1929,(R Z5361 u102 102),Z1929,Z1929⟩,⟨(R u117 Z2752 117),Z6066,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4172,Z7301,(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5019,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2159,(R Z5479 u91 91),Z2159,Z2159⟩,⟨(R u57 Z3014 57),Z6336,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4350 u91 91),Z7484,(R u68 Z590 68)⟩,⟨Z1504,(R Z5133 u102 102),Z1504,Z1504⟩,⟨Z2325,Z5600,Z2325,Z2325⟩,⟨Z3417,Z6544,Z3417,Z3417⟩⟩,⟨⟨Z728,(R Z4506 u102 102),(R Z7683 u88 88),Z728⟩,⟨Z1680,(R (R Z5247 u87 87) u102 102),Z1680,Z1680⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z5755 u114 114),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,⟨Z3613,Z6904,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3878,Z7183,(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),Z4941,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,(R Z5391 u114 114),Z1990,Z1990⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6118,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u87 87),Z7389,(R u65 Z430 65)⟩,⟨Z1320,(R Z5064 u87 87),Z1320,Z1320⟩,⟨Z2187,(R (R Z5515 u93 93) u114 114),Z2187,Z2187⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6384,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4397 u93 93) u114 114),Z7525,(R Z651 u93 93)⟩,⟨(R u78 Z1545 78),Z5160,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2362 48),Z5627,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3469,Z6616,Z3469,Z3469⟩⟩,⟨⟨Z747,Z4560,Z7738,Z747⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5276 u63 63) u87 87),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2581,(R (R Z5806 u63 63) u114 114),Z2581,Z2581⟩,⟨Z3682,Z6929,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z6937,(R u1 Z14 1)⟩,⟨Z752,Z4582,Z7751,Z752⟩,⟨Z1782,(R (R Z5286 u87 87) u114 114),Z1782,Z1782⟩,⟨Z2621,(R Z5826 u114 114),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z207 65),Z4050,Z7191,(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),Z4950,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2003,(R Z5406 u114 114),Z2003,Z2003⟩,⟨(R u120 Z2891 120),Z6138,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z456,(R (R Z4230 u87 87) u114 114),Z7403,Z456⟩,⟨Z1330,(R (R Z5072 u63 63) u87 87),Z1330,Z1330⟩,⟨Z2195,(R (R Z5522 u93 93) u102 102),Z2195,Z2195⟩,⟨(R u64 Z3171 64),Z6410,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4413 u93 93),Z7557,(R u78 Z683 78)⟩,⟨Z1555,(R Z5171 u63 63),Z1555,Z1555⟩,⟨(R u78 Z2393 78),(R (R Z5642 u63 63) u114 114),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3477,Z6640,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z6978 u88 88),(R u65 Z32 65)⟩,⟨(R Z809 u112 112),Z4642,Z7799,(R Z809 u112 112)⟩,⟨(R u4 Z1833 4),(R (R Z5321 u91 91) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),Z5972,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z281,Z4113,Z7238,Z281⟩,⟨(R Z1124 u88 88),(R (R Z4973 u93 93) u114 114),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u48 Z2041 48),(R Z5432 u91 91),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2928 57),Z6220,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,Z4264,(R Z7431 u88 88),Z517⟩,⟨Z1359,(R (R Z5096 u91 91) u114 114),Z1359,Z1359⟩,⟨Z2233,(R (R Z5545 u93 93) u114 114),Z2233,Z2233⟩,⟨Z3321,(R Z6456 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),Z4433,Z7618,(R u78 Z699 78)⟩,⟨Z1606,(R (R Z5207 u63 63) u87 87),Z1606,Z1606⟩,⟨Z2441,(R (R Z5674 u102 102) u114 114),Z2441,Z2441⟩,⟨Z3542,Z6760,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,Z7031,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z914 u114 114),(R Z4731 u63 63),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u53 Z1874 53),Z5342,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6036,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4144 u102 102),Z7274,(R u4 Z341 4)⟩,⟨Z1185,(R Z5000 u102 102),Z1185,Z1185⟩,⟨(R u121 Z2125 121),(R Z5456 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z6310,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4314 u91 91) u93 93),Z7463,(R u4 Z563 4)⟩,⟨(R u124 Z1439 124),Z5118,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2295,(R Z5579 u93 93),Z2295,Z2295⟩,⟨Z3378,Z6498,Z3378,Z3378⟩⟩,⟨⟨Z715,(R Z4467 u63 63),(R Z7656 u88 88),Z715⟩,⟨(R u64 Z1625 64),(R (R Z5230 u87 87) u93 93),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2459 48),(R Z5719 u114 114),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3581,Z6839,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3840,Z7150,(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R Z4927 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z5371,Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z6076,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4188 u63 63),(R Z7339 u88 88),(R u1 Z392 1)⟩,⟨Z1300,Z5034,Z1300,Z1300⟩,⟨Z2169,(R (R Z5494 u91 91) u114 114),Z2169,Z2169⟩,⟨(R u124 Z3098 124),Z6351,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z618,(R (R Z4367 u63 63) u91 91),Z7493,Z618⟩,⟨Z1513,Z5143,Z1513,Z1513⟩,⟨Z2346,Z5608,Z2346,Z2346⟩,⟨Z3425,Z6562,Z3425,Z3425⟩⟩,⟨⟨Z735,(R (R Z4512 u63 63) u102 102),Z7706,Z735⟩,⟨(R u65 Z1700 65),(R (R Z5253 u87 87) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2476 48),Z5766,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨Z3642,Z6911,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6942,(R u65 Z20 65)⟩,⟨Z756,(R Z4587 u63 63),Z7759,Z756⟩,⟨Z1808,(R (R Z5301 u87 87) u114 114),Z1808,Z1808⟩,⟨Z2635,(R Z5837 u63 63),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z4060,Z7195,(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R Z4955 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,(R Z5417 u63 63),Z2010,Z2010⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6170,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4246 u87 87),Z7412,(R Z465 u14 14)⟩,⟨Z1336,(R Z5076 u102 102),Z1336,Z1336⟩,⟨Z2206,(R (R Z5527 u93 93) u102 102),Z2206,Z2206⟩,⟨(R Z3205 u128 128),Z6418,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4418 u63 63) u93 93),(R Z7573 u88 88),(R u78 Z687 78)⟩,⟨Z1561,Z5185,Z1561,Z1561⟩,⟨(R u48 Z2403 48),(R Z5653 u102 102),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,Z6666,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,Z6995,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R Z4674 u114 114),Z7813,(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),(R Z5327 u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z5998,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z303,(R Z4120 u63 63),Z7250,Z303⟩,⟨(R Z1128 u88 88),(R Z4979 u102 102),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2083,(R Z5438 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6254,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z541,Z4276,Z7441,Z541⟩,⟨Z1394,(R (R Z5103 u93 93) u102 102),Z1394,Z1394⟩,⟨(R Z2240 u123 123),(R Z5551 u93 93),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3337,(R Z6464 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z703 78),Z4438,Z7627,(R u78 Z703 78)⟩,⟨(R u64 Z1613 64),(R (R Z5211 u87 87) u91 91),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2445,(R (R Z5681 u102 102) u114 114),Z2445,Z2445⟩,⟨Z3547,Z6789,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,Z7049,(R u4 Z152 4)⟩,⟨Z935,(R Z4907 u93 93),Z935,Z935⟩,⟨(R u53 Z1891 53),Z5350,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),Z6050,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4151,Z7283,(R u4 Z351 4)⟩,⟨(R Z1207 u56 56),(R Z5006 u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2138,(R (R Z5463 u63 63) u91 91),Z2138,Z2138⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6318,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4322 u91 91) u102 102),Z7474,(R u68 Z577 68)⟩,⟨Z1470,Z5125,Z1470,Z1470⟩,⟨Z2310,(R Z5588 u102 102),Z2310,Z2310⟩,⟨Z3385,Z6520,Z3385,Z3385⟩⟩,⟨⟨Z719,(R Z4476 u102 102),(R Z7663 u88 88),Z719⟩,⟨Z1638,(R Z5236 u87 87),Z1638,Z1638⟩,⟨(R u48 Z2463 48),Z5730,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3589,Z6860,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,Z7173,(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R Z4932 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1948,(R Z5376 u114 114),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6085,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4196 u87 87) u91 91),Z7364,(R u65 Z415 65)⟩,⟨Z1310,(R (R Z5046 u63 63) u114 114),Z1310,Z1310⟩,⟨Z2178,(R (R Z5502 u63 63) u91 91),Z2178,Z2178⟩,⟨(R u124 (R Z3102 u123 123) 124),Z6364,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4374 u93 93) u102 102),(R Z7508 u88 88),(R u78 Z626 78)⟩,⟨Z1537,Z5149,Z1537,Z1537⟩,⟨(R u48 Z2350 48),(R Z5616 u63 63),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,Z6588,Z3445,Z3445⟩⟩,⟨⟨Z739,(R Z4530 u114 114),Z7727,Z739⟩,⟨Z1724,(R (R Z5262 u87 87) u114 114),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5781,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3651,Z6917,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z6961,(R u65 Z24 65)⟩,⟨(R Z779 u14 14),Z4614,Z7778,(R Z779 u14 14)⟩,⟨Z1816,(R (R Z5312 u63 63) u87 87),Z1816,Z1816⟩,⟨(R Z2660 u123 123),(R Z5868 u63 63),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z228,(R Z4076 u102 102),Z7199,Z228⟩,⟨Z1088,(R Z4964 u91 91),Z1088,Z1088⟩,⟨Z2025,(R (R Z5421 u91 91) u93 93),Z2025,Z2025⟩,⟨(R u57 Z2914 57),(R Z6186 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4253 u91 91),Z7419,(R u78 Z478 78)⟩,⟨Z1340,Z5080,Z1340,Z1340⟩,⟨Z2214,(R Z5533 u93 93),Z2214,Z2214⟩,⟨Z3209,Z6432,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z691 78),(R Z4422 u102 102),Z7586,(R u78 Z691 78)⟩,⟨Z1570,(R (R Z5194 u87 87) u93 93),Z1570,Z1570⟩,⟨(R u48 Z2410 48),(R (R Z5662 u63 63) u102 102),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3503,Z6690,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3775,Z7005,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,(R Z4688 u114 114),Z7834,Z864⟩,⟨(R u68 Z1854 68),(R Z5331 u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6010,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,Z4127,Z7254,Z329⟩,⟨Z1137,Z4989,Z1137,Z1137⟩,⟨(R u57 Z2100 57),(R (R Z5444 u91 91) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z6296,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,(R Z4292 u114 114),Z7449,Z546⟩,⟨Z1415,(R Z5107 u93 93),Z1415,Z1415⟩,⟨(R u48 Z2253 48),(R (R Z5558 u63 63) u93 93),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3352,(R Z6474 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z707,(R Z4448 u114 114),(R Z7640 u88 88),Z707⟩,⟨Z1617,(R (R (R Z5221 u63 63) u87 87) u91 91),Z1617,Z1617⟩,⟨(R Z2449 u112 112),(R (R Z5693 u102 102) u114 114),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3566,Z6808,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3808,Z7075,(R u4 Z158 4)⟩,⟨(R Z966 u87 87),Z4913,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1914 117),(R Z5354 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),Z6060,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4166 u114 114),Z7296,(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z5013,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R (R Z5472 u63 63) u91 91),Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z6330,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4340 u91 91),Z7480,(R u68 Z586 68)⟩,⟨Z1500,(R Z5129 u102 102),Z1500,Z1500⟩,⟨Z2319,(R Z5596 u102 102),Z2319,Z2319⟩,⟨Z3412,Z6538,Z3412,Z3412⟩⟩,⟨⟨Z723,(R (R Z4490 u102 102) u114 114),(R Z7674 u88 88),Z723⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5242 u87 87),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u48 Z2467 48),Z5745,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3595,Z6896,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3875,Z7180,(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R Z4938 u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1978,(R Z5384 u114 114),Z1978,Z1978⟩,⟨(R u53 Z2819 53),Z6110,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4204 u87 87),Z7372,(R u65 Z424 65)⟩,⟨Z1316,(R (R Z5061 u87 87) u102 102),Z1316,Z1316⟩,⟨Z2184,(R Z5511 u93 93),Z2184,Z2184⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6372,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4384 u93 93),Z7518,(R u78 Z634 78)⟩,⟨(R u78 Z1542 78),(R Z5156 u63 63),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2356,Z5623,Z2356,Z2356⟩,⟨Z3464,Z6610,Z3464,Z3464⟩⟩,⟨⟨Z744,(R Z4550 u63 63),Z7735,Z744⟩,⟨Z1736,(R Z5269 u87 87),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5794,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,Z6926,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z6966,(R u65 Z28 65)⟩,⟨Z790,(R Z4626 u114 114),Z7787,Z790⟩,⟨(R u4 Z1825 4),(R Z5316 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z5958,Z2669,Z2669⟩⟩,⟨⟨(R Z254 u14 14),Z4092,Z7220,(R Z254 u14 14)⟩,⟨Z1101,(R Z4968 u93 93),Z1101,Z1101⟩,⟨Z2029,(R (R Z5426 u91 91) u93 93),Z2029,Z2029⟩,⟨(R u57 Z2920 57),Z6198,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4260 u93 93),(R Z7425 u88 88),Z493⟩,⟨Z1348,(R (R Z5088 u91 91) u93 93),Z1348,Z1348⟩,⟨Z2220,(R Z5540 u93 93),Z2220,Z2220⟩,⟨(R Z3263 u123 123),Z6442,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z695 78),Z4428,Z7593,(R u78 Z695 78)⟩,⟨(R (R Z1602 u91 91) u93 93),(R Z5199 u87 87),(R (R Z1602 u91 91) u93 93),(R (R Z1602 u91 91) u93 93)⟩,⟨Z2419,(R Z5667 u102 102),Z2419,Z2419⟩,⟨Z3534,(R Z6719 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,Z7018,(R u4 (R u1 Z89 1) 4)⟩,⟨Z885,Z4704,Z7849,Z885⟩,⟨(R u68 Z1862 68),(R Z5338 u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6020,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,(R Z4136 u93 93),Z7262,Z334⟩,⟨Z1151,(R Z4993 u102 102),Z1151,Z1151⟩,⟨(R u121 Z2117 121),(R (R Z5449 u91 91) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6302 u88 88),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z555 4),Z4308,Z7456,(R u4 Z555 4)⟩,⟨(R u124 Z1433 124),(R (R Z5114 u63 63) u93 93),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u124 Z2278 124),(R (R Z5565 u63 63) u93 93),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3372,(R Z6482 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z711,Z4462,(R Z7648 u88 88),Z711⟩,⟨(R u64 Z1621 64),(R (R Z5225 u87 87) u93 93),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2455 48),(R (R Z5701 u63 63) u102 102),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3575,(R Z6826 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,Z7082,(R u68 Z162 68)⟩,⟨Z970,(R (R Z4922 u87 87) u91 91),Z970,Z970⟩,⟨Z1931,(R (R Z5362 u63 63) u102 102),Z1931,Z1931⟩,⟨Z2753,Z6068,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z378 68),Z4181,Z7302,(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z5021,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,(R (R Z5480 u63 63) u91 91),Z2161,Z2161⟩,⟨(R u57 Z3015 57),Z6338,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4352 u91 91),(R Z7489 u88 88),(R u68 Z592 68)⟩,⟨Z1505,(R Z5136 u102 102),Z1505,Z1505⟩,⟨Z2336,(R Z5602 u114 114),Z2336,Z2336⟩,⟨Z3418,Z6546,Z3418,Z3418⟩⟩,⟨⟨Z729,(R Z4508 u102 102),Z7688,Z729⟩,⟨(R u65 Z1689 65),(R (R Z5248 u87 87) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z5759,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3620,(R Z6905 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3879,Z7184,(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),Z4942,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,Z5392,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6122 u88 88),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u87 87),Z7392,(R u65 Z431 65)⟩,⟨Z1325,(R Z5065 u87 87),Z1325,Z1325⟩,⟨Z2188,(R Z5516 u93 93),Z2188,Z2188⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6386,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4398 u93 93) u114 114),Z7528,(R u78 Z679 78)⟩,⟨(R u78 Z1546 78),Z5163,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2365,Z5630,Z2365,Z2365⟩,⟨Z3470,Z6618,Z3470,Z3470⟩⟩,⟨⟨Z748,(R Z4566 u114 114),Z7739,Z748⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5277 u87 87),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2582,Z5809,Z2582,Z2582⟩,⟨Z3683,Z6933,Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30302 ok30302)
